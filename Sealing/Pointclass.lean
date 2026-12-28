import Sealing.Branches

/-! The singleton argument of O.6. For each forcing bound the choice
of the closed inner universe may be different. A context specifies
which inputs and which branches are present. -/
namespace Sealing.Positive
universe u
variable {L : Type u} {G : Ground.{u}}

structure Context (L : Type u) where
  real : Stream L → Prop
  witness : ∀ T : Type u, Stream T → Prop

def Context.has (c : Context L) {T : Type u} (t : Trees L T) (s : Bool) (x : Stream L) :=
  Projects t (c.witness T) s x

structure Bound (L : Type u) where
  ground : Context L
  available : ∀ T : Type u, Trees L T → Prop
  Extension : Type u
  ext : Extension → Context L

/-- Positive projection in the ground and complementarity for
all extensions at the given bound. -/
def BaireAt (b : Bound L) (A : Stream L → Prop) : Prop :=
  ∃ (T : Type u) (t : Trees L T), b.available T t ∧
    (∀ x, b.ground.real x → (b.ground.has t true x ↔ A x)) ∧
    ∀ e x, (b.ext e).real x →
      ((b.ext e).has t true x ↔ ¬ (b.ext e).has t false x)

/-- The inner pairs of trees, a rank on the ground product, and
the nice-name comparison for the given forcing. Ground correctness
is only required for a single chosen sign on each old real. -/
structure LocalTrees (b : Bound L) (A : Stream L → Prop) where
  T : Type u
  t : Trees L T
  groundPair : b.available T t
  rank : CrossRank t t
  inner : Context L
  innerExt : b.Extension → Context L
  groundReals : ∀ x, b.ground.real x → inner.real x
  newReals : ∀ e x, (b.ext e).real x → (innerExt e).real x
  oldBranch : ∀ y, inner.witness T y → b.ground.witness T y
  newBranch : ∀ e y, (innerExt e).witness T y → (b.ext e).witness T y
  decides : ∀ x, inner.real x → ∃ s, inner.has t s x ∧ Verdict s (A x)
  covers : ∀ e x, (innerExt e).real x → ∃ s, (innerExt e).has t s x

theorem LocalTrees.baire {b : Bound L} {A : Stream L → Prop} (c : LocalTrees b A) :
    BaireAt b A := by
  refine ⟨c.T,c.t,c.groundPair,?_,?_⟩
  · intro x hx
    obtain ⟨s,⟨y,hy,hb⟩,h⟩ := c.decides x (c.groundReals x hx)
    have v : b.ground.has c.t s x := ⟨y,c.oldBranch y hy,hb⟩
    constructor
    · exact fun hp => h.mp (c.rank.same v hp)
    · exact fun ha => (h.mpr ha) ▸ v
  · intro e x hx
    obtain ⟨s,y,hy,hb⟩ := c.covers e x (c.newReals e x hx)
    have v : (b.ext e).has c.t s x := ⟨y,c.newBranch e y hy,hb⟩
    constructor
    · intro hp hn
      have bad : true = false := c.rank.same hp hn
      cases bad
    · intro hn
      cases s with
      | true => exact v
      | false => exact False.elim (hn v)

/-- Inputs from O.4 and O.6. The digit alphabet is ω in the intended
interpretation. Determinacy transfer is a separate set-theoretic input. -/
structure RealData (G : Ground.{u}) where
  inK : G.Point → Prop
  inD : G.Point → Prop
  ordinaryAD : Prop
  familyAD : Prop
  ordinary : ordinaryAD ∧ ∀ a, inD a ↔ G.ub a
  inclusion : ∀ a, inD a → inK a
  Digit : Type u
  hasReal : G.Point → Stream Digit → Prop
  singleton : Stream Digit → G.Point
  internal : ∀ a, inK a → ∃ Y : Family G, ∀ x,
    G.mem Y.val (singleton x) ↔ hasReal a x
  Size : Type u
  bound : Size → Bound Digit
  characterization : ∀ a, G.ub a ↔ ∀ i, BaireAt (bound i) (hasReal a)
  produce : ∀ i (Y : Family G), LocalTrees (bound i) (fun x => G.mem Y.val (singleton x))
  transferAD : ordinaryAD → (∀ a, inD a ↔ inK a) → familyAD

def RealData.conclusion (r : RealData G) :=
  (r.ordinaryAD ∧ ∀ a, r.inD a ↔ G.ub a) ∧
  (∀ a, r.inK a ↔ G.ub a) ∧ r.familyAD

theorem RealData.sealed (r : RealData G) : r.conclusion := by
  have eq : ∀ a, r.inK a ↔ G.ub a := by
    intro a
    constructor
    · intro hk
      obtain ⟨Y,h⟩ := r.internal a hk
      apply (r.characterization a).mpr
      intro b
      have he : (fun x => G.mem Y.val (r.singleton x)) = r.hasReal a :=
        funext fun x => propext (h x)
      rw [← he]
      exact (r.produce b Y).baire
    · exact fun hu => r.inclusion a ((r.ordinary.2 a).mpr hu)
  exact ⟨r.ordinary,eq,r.transferAD r.ordinary.1
    (fun a => (r.ordinary.2 a).trans (eq a).symm)⟩

end Sealing.Positive
