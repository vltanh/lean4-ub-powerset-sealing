import Std

/-! Branch calculation for K.1 and O.3. The universes of finite nodes
may differ. All old functions on a level can be transported separately,
even if the sequence selecting them is new. -/
namespace Sealing.Positive

universe u

/-- At level n, the valid nodes are coded in X, and pred n projects
a node of level n+1. The filter predicates ignore invalid codes. -/
structure Chain (X : Type u) where
  large : Nat → (X → Prop) → Prop
  pred : Nat → X → X
  top : ∀ n, large n (fun _ => True)
  mono : ∀ n A B, large n A → (∀ x, A x → B x) → large n B
  inter : ∀ n A B, large n A → large n B → large n (fun x => A x ∧ B x)
  pull : ∀ n A, large n A → large (n+1) (fun x => A (pred n x))

variable {X Y O : Type u}

def Chain.good (c : Chain X) : Prop :=
  ∀ A : Nat → X → Prop, (∀ n, c.large n (A n)) →
    ∃ t : Nat → X, (∀ n, c.pred n (t (n+1)) = t n) ∧ ∀ n, A n (t n)

def Chain.falls (c : Chain X) (lt : O → O → Prop) (r : Nat → X → O) :=
  ∀ n, c.large (n+1) (fun x => lt (r (n+1) x) (r n (c.pred n x)))

theorem Chain.incompatible {c : Chain X} {lt : O → O → Prop} {r : Nat → X → O}
    (wf : WellFounded lt) (h : c.falls lt r) (g : c.good) : False := by
  let A : Nat → X → Prop
    | 0 => fun _ => True
    | n+1 => fun x => lt (r (n+1) x) (r n (c.pred n x))
  -- Use the large set of all nodes at level zero from the good system.
  have h0 : c.large 0 (fun _ => True) := c.top 0
  have hA : ∀ n, c.large n (A n) := by
    intro n
    cases n with
    | zero => exact h0
    | succ n => exact h n
  obtain ⟨t,ht,ha⟩ := g A hA
  have drop : ∀ n, lt (r (n+1) (t (n+1))) (r n (t n)) := by
    intro n
    have b : lt (r (n+1) (t (n+1))) (r n (c.pred n (t (n+1)))) := ha (n+1)
    rwa [ht] at b
  suffices ∀ z, ∀ n, r n (t n) = z → False from this _ 0 rfl
  intro z
  induction z using wf.induction with
  | h z ih =>
    intro n he
    exact ih _ (he ▸ drop n) (n+1) rfl

/-- Small forcing: for every node a condition in the generic
decides a value. For each fixed condition its partial function,
extended by a default, belongs to the ground. -/
structure Decisions (c : Chain X) (old : Nat → (X → O) → Prop) where
  Condition : Type u
  concentrate : ∀ n (f : X → Condition), ∃ p, c.large n (fun x => f x = p)
  decide : ∀ n (r : X → O), ∃ (which : X → Condition) (read : Condition → X → O),
    (∀ p, old n (read p)) ∧ ∀ x, read (which x) x = r x

variable {c : Chain X} {d : Chain Y} {old : Nat → (X → O) → Prop}

theorem Decisions.approx (D : Decisions c old) (n) (r : X → O) :
    ∃ s, old n s ∧ c.large n (fun x => s x = r x) := by
  obtain ⟨q,f,hf,hr⟩ := D.decide n r
  obtain ⟨p,hp⟩ := D.concentrate n q
  exact ⟨f p,hf p,c.mono _ _ _ hp (fun x hx => by rw [← hx,hr])⟩

theorem Decisions.approx_falls (D : Decisions c old) (lt : O → O → Prop)
    (r : Nat → X → O) (h : c.falls lt r) :
    ∃ s, (∀ n, old n (s n)) ∧ c.falls lt s := by
  have localEq := fun n => D.approx n (r n)
  let s := fun n => Classical.choose (localEq n)
  have hs : ∀ n, old n (s n) ∧ c.large n (fun x => s n x = r n x) :=
    fun n => Classical.choose_spec (localEq n)
  refine ⟨s,fun n => (hs n).1,?_⟩
  intro n
  have both := c.inter _ _ _ (hs (n+1)).2 (c.pull _ _ (hs n).2)
  apply c.mono _ _ _ (c.inter _ _ _ both (h n))
  rintro x ⟨⟨h1,h2⟩,h3⟩
  change lt (s (n+1) x) (s n (c.pred n x))
  rwa [h1,h2]

/-- Rank extraction from a failed thread test, cofinality on
measure-one sets, and transfer of individual ground inequalities.
O and P can be bounded ordinal segments in a metatheory. -/
structure ChainCopy (c : Chain X) (d : Chain Y) where
  O : Type u
  P : Type u
  lt : O → O → Prop
  rel : P → P → Prop
  wf : WellFounded rel
  embed : Nat → X → Y
  commutes : ∀ n x, d.pred n (embed (n+1) x) = embed n (c.pred n x)
  shrink : ∀ n A, d.large n A → c.large n (fun x => A (embed n x))
  failure : ¬ c.good → ∃ r, c.falls lt r
  oldFn : Nat → (X → O) → Prop
  decisions : Decisions c oldFn
  image : Nat → (X → O) → Y → P
  elementary : ∀ n f g, oldFn (n+1) f → oldFn n g →
    c.large (n+1) (fun x => lt (f x) (g (c.pred n x))) →
    d.large (n+1) (fun y => rel (image (n+1) f y) (image n g (d.pred n y)))

theorem ChainCopy.correct (p : ChainCopy c d) : c.good ↔ d.good := by
  constructor
  · intro h A hA
    obtain ⟨t,ht,ha⟩ := h _ (fun n => p.shrink n (A n) (hA n))
    exact ⟨fun n => p.embed n (t n), fun n => by rw [p.commutes, ht], ha⟩
  · intro h
    apply Classical.byContradiction
    intro bad
    obtain ⟨r,hr⟩ := p.failure bad
    obtain ⟨s,hs,fall⟩ := p.decisions.approx_falls _ r hr
    have down : d.falls p.rel (fun n => p.image n (s n)) :=
      fun n => p.elementary n _ _ (hs (n+1)) (hs n) (fall n)
    exact Chain.incompatible p.wf down h

/-- For an alphabet of arbitrary rank this compares decoded sets
extensionally, allowing malformed inputs with the empty default. -/
theorem decode_equal {R : Type u} {valid valid' : Prop} (hv : valid ↔ valid')
    (C : R → Chain X) (D : R → Chain Y) (p : ∀ x, valid → ChainCopy (C x) (D x)) :
    (fun x => valid ∧ (C x).good) = (fun x => valid' ∧ (D x).good) := by
  funext x
  exact propext ⟨fun ⟨v,h⟩ => ⟨hv.mp v, (p x v).correct.mp h⟩,
    fun ⟨w,h⟩ => ⟨hv.mpr w,(p x (hv.mpr w)).correct.mpr h⟩⟩

end Sealing.Positive
