import Std

/-!
A tree is tested on simultaneous finite prefixes of an input and a witness.
The two alphabets, and the sets of available countable sequences, may change.
A presentation by finite tests need not itself be prefix closed: taking all
prefixes in 'Branch' has the same effect as first pruning bad extensions.
-/
namespace Sealing.Positive

universe u
abbrev Stream (A : Type u) := Nat → A

def initial {A : Type u} (x : Stream A) : Nat → List A
  | 0 => []
  | n+1 => x n :: initial x n

theorem initial_map {A B : Type u} (x : Stream A) (f : A → B) (n : Nat) :
    initial (f ∘ x) n = (initial x n).map f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [initial, ih, List.map_cons, Function.comp_apply]

structure Trees (L T : Type u) where
  node : Bool → List L → List T → Prop

variable {L T I S : Type u}
def Branch (t : Trees L T) (b : Bool) (x : Stream L) (y : Stream T) : Prop :=
  ∀ n, t.node b (initial x n) (initial y n)

def Projects (t : Trees L T) (allowed : Stream T → Prop) (b : Bool)
    (x : Stream L) : Prop := ∃ y, allowed y ∧ Branch t b x y

/-- Membership of each *finite* node, with no assumption about oldness
of either infinite sequence. -/
structure Copy (a : Trees L T) (b : Trees I S) where
  input : L → I
  witness : T → S
  finite : ∀ s x y, a.node s x y → b.node s (x.map input) (y.map witness)

theorem Copy.branch {a : Trees L T} {b : Trees I S} (c : Copy a b)
    {s x y} (p : Branch a s x y) : Branch b s (c.input ∘ x) (c.witness ∘ y) := by
  intro n
  rw [initial_map, initial_map]
  exact c.finite _ _ _ (p n)

/-- Ranks on the synchronized product of trees of opposite signs.
One order can code both orientations by disjoint union. -/
structure CrossRank (a : Trees L T) (b : Trees L S) where
  O : Type u
  lt : O → O → Prop
  wf : WellFounded lt
  rank : Bool → List L → List T → List S → O
  drop : ∀ s x y z i j k,
    a.node s x y → b.node (!s) x z →
    a.node s (i::x) (j::y) → b.node (!s) (i::x) (k::z) →
    lt (rank s (i::x) (j::y) (k::z)) (rank s x y z)

theorem CrossRank.same {a : Trees L T} {b : Trees L S} (r : CrossRank a b)
    {wa wb s t x} (p : Projects a wa s x) (q : Projects b wb t x) : s = t := by
  apply Classical.byContradiction
  intro neq
  have et : t = !s := by cases t <;> cases s <;> simp_all
  subst t
  obtain ⟨y, _, py⟩ := p
  obtain ⟨z, _, pz⟩ := q
  let f := fun n => r.rank s (initial x n) (initial y n) (initial z n)
  have desc : ∀ n, r.lt (f (n+1)) (f n) :=
    fun n => r.drop s _ _ _ (x n) (y n) (z n) (py n) (pz n) (py (n+1)) (pz (n+1))
  suffices ∀ o, ∀ n, f n = o → False from this _ 0 rfl
  intro o
  induction o using r.wf.induction with
  | h o ih =>
    rintro n rfl
    exact ih _ (desc n) (n+1) rfl

/-- An internal universe of sets of reals and families. Families are
internal subsets of the pointclass, including ones not yet known to be
in the definable powerset. -/
structure Ground where
  Point : Type u
  Fam : Type u
  ub : Point → Prop
  mem : Fam → Point → Prop
  subset : ∀ f p, mem f p → ub p
  ext : ∀ f g, (∀ p, mem f p ↔ mem g p) → f = g
  adm : Fam → Prop

abbrev Family (G : Ground) := {Y : G.Fam // G.adm Y}
abbrev UB (G : Ground) := {B : G.Point // G.ub B}

structure Chart (G : Ground.{u}) (L T : Type u) where
  input : Stream L → Prop
  witness : Stream T → Prop
  decode : Stream L → G.Point
  trees : Trees L T

/-- Values of the dictionary away from available inputs are ignored. -/
def Chart.has {G : Ground.{u}} (C : Chart G L T) (s : Bool) (x : Stream L) :=
  Projects C.trees C.witness s x

def Chart.covers {G : Ground.{u}} (C : Chart G L T) : Prop :=
  ∀ p, G.ub p → ∃ x, C.input x ∧ C.decode x = p

/-- A sign is sound on a given code. -/
def Verdict (s : Bool) (P : Prop) := (s = true ↔ P)

/-- A classifier for a family in a particular extension. -/
structure Classifies {G : Ground.{u}} (C : Chart G L T) (F : G.Fam) : Prop where
  covers : C.covers
  total : ∀ x, C.input x → ∃ s, C.has s x
  sound : ∀ x s, C.input x → C.has s x → Verdict s (G.mem F (C.decode x))

/-- For the companion calculation, a code occurs at a bounded stage
of the collapse. A small name through a deciding condition provides
one certificate. Ranks in the ground exclude all certificates of the
opposite sign, even ones from other stages. -/
structure StageData {G : Ground.{u}} (C : Chart G L T) (F : G.Fam) where
  covers : C.covers
  Stage : Type u
  reads : Stage → Stream L → Prop
  sign : Stage → Bool
  bounded : ∀ x, C.input x → ∃ a, reads a x
  decision : ∀ x a, C.input x → reads a x → Verdict (sign a) (G.mem F (C.decode x))
  certificate : ∀ x a, C.input x → reads a x → C.has (sign a) x
  ranks : CrossRank C.trees C.trees

theorem StageData.correct {G : Ground.{u}} {C : Chart G L T} {F : G.Fam}
    (d : StageData C F) : Classifies C F := by
  refine ⟨d.covers, ?_, ?_⟩
  · intro x hx
    obtain ⟨a,h⟩ := d.bounded x hx
    exact ⟨_,d.certificate x a hx h⟩
  · intro x s hx b
    obtain ⟨a,h⟩ := d.bounded x hx
    rw [d.ranks.same b (d.certificate x a hx h)]
    exact d.decision x a hx h

/-- Two independent tests agree on all families' membership bits, provided
the old products have ranks and their decodings agree on the new inputs. -/
structure Comparison (G : Ground.{u}) (F H : G.Fam) where
  Label : Type u
  Left : Type u
  Right : Type u
  a : Chart G Label Left
  b : Chart G Label Right
  ra : Classifies a F
  rb : Classifies b H
  shared : ∀ x, a.input x → b.input x ∧ b.decode x = a.decode x
  ranks : CrossRank a.trees b.trees

theorem Comparison.equal {G : Ground} {F H : G.Fam} (c : Comparison G F H) :
    F = H := by
  apply G.ext
  intro p
  by_cases hp : G.ub p
  · obtain ⟨x, hx, rfl⟩ := c.ra.covers p hp
    obtain ⟨hy, eq⟩ := c.shared x hx
    obtain ⟨s, ps⟩ := c.ra.total x hx
    obtain ⟨t, pt⟩ := c.rb.total x hy
    have et := c.ranks.same ps pt
    have hb := c.rb.sound x t hy pt
    rw [eq, ← et] at hb
    exact (c.ra.sound x s hx ps).symm.trans hb
  · exact ⟨fun h => False.elim (hp (G.subset F p h)),
      fun h => False.elim (hp (G.subset H p h))⟩

end Sealing.Positive
