import Sealing.Diagrams
import Sealing.Pointclass

/-! Theorem 1.2 relative to the set-theoretic inputs. An arrow may
have many presentations. Only a single joint choice on each triangle
has to admit a comparison by product ranks. -/
namespace Sealing.Positive
universe u
variable {O : Type u} [LT O] {G H : Ground.{u}}

/-- A set-indexed diagram of forcing extensions. Realization, term
generation, common-collapse computations, and construction of the
ranked trees belong to the hypotheses. No maps on K are supplied. -/
structure System (O : Type u) [LT O] where
  X : Type u
  step : X → X → Prop
  refl : ∀ x, step x x
  trans : ∀ {x y z}, step x y → step y z → step x z
  g : X → Ground.{u}
  m : ∀ x, Model O (g x)
  reals : ∀ x, RealData (g x)
  Aux : ∀ {x y}, step x y → Type u
  choose : ∀ {x y} (e : step x y), Aux e
  pair : ∀ {x y} (e : step x y), Aux e → Pair (g x) (g y)
  span : ∀ {x y} (e : step x y) a, Span (m x) (m y) (pair e a)
  interp : ∀ {x y}, step x y → UB (g x) → UB (g y)
  points : ∀ {x y} (e : step x y) a, (pair e a).point = interp e
  trivial : ∀ x, interp (refl x) = id
  successive : ∀ {x y z} (e : step x y) (f : step y z),
    interp (trans e f) = interp f ∘ interp e
  sameStar : ∀ x a Y, ((pair (refl x) a).descent Y).star.val =
    (pair (refl x) a).j.family Y.val
  overlap : ∀ {x y} (e : step x y) a b Y, Overlap
    ((pair e a).descent Y) ((pair e b).descent Y)
  joint : ∀ {x y z} (e : step x y) (f : step y z),
    ∃ (a : Aux e) (b : Aux f) (c : Aux (trans e f)), ∀ Y,
    Nonempty (Overlap ((pair (trans e f) c).descent Y)
      ((pair f b).descent ((pair e a).image Y)))

namespace System
variable (S : System O) {x y z : S.X}

def chosen (e : S.step x y) := S.pair e (S.choose e)

theorem independent (e : S.step x y) (a : S.Aux e) :
    (S.pair e a).image = (S.chosen e).image := by
  funext Y
  exact Subtype.ext (S.overlap e a (S.choose e) Y).equal

theorem self (x : S.X) : (S.chosen (S.refl x)).image = id := by
  let p := S.chosen (S.refl x)
  funext Y
  apply Subtype.ext
  exact p.j.injective ((p.align Y).trans (S.sameStar x _ Y))

theorem triangle (e : S.step x y) (f : S.step y z) :
    (S.chosen (S.trans e f)).image = (S.chosen f).image ∘ (S.chosen e).image := by
  obtain ⟨a,b,c,h⟩ := S.joint e f
  rw [← S.independent e a, ← S.independent f b, ← S.independent (S.trans e f) c]
  funext Y
  obtain ⟨w⟩ := h Y
  exact Subtype.ext w.equal

noncomputable def pi (e : S.step x y) := lift (S.m x) (S.m y) (S.chosen e)

theorem unique_choice (e : S.step x y) (a : S.Aux e) :
    lift (S.m x) (S.m y) (S.pair e a) = S.pi e := by
  funext v
  unfold pi lift Pair.sub
  rw [S.independent e a, S.points e a, show (S.chosen e).point = _ from S.points e (S.choose e)]

theorem id_map (x : S.X) : S.pi (S.refl x) = id := by
  funext v
  unfold pi lift Pair.sub
  have h : (S.chosen (S.refl x)).point = id :=
    (S.points _ _).trans (S.trivial x)
  rw [S.self, h, Term.identity]
  exact (S.m x).rep_eq v

theorem compose (e : S.step x y) (f : S.step y z) :
    S.pi (S.trans e f) = S.pi f ∘ S.pi e := by
  have h : (S.chosen (S.trans e f)).point = (S.chosen f).point ∘ (S.chosen e).point := by
    unfold chosen
    rw [S.points, S.points, S.points, S.successive]
  have sub : (S.chosen (S.trans e f)).sub (O := O) =
      (S.chosen f).sub ∘ (S.chosen e).sub := by
    unfold Pair.sub
    rw [Term.compose, S.triangle, h, Function.comp_id]
  funext v
  change (S.m z).denote ((S.chosen (S.trans e f)).sub ((S.m x).rep v)) =
    lift _ _ (S.chosen f) ((S.m y).denote ((S.chosen e).sub ((S.m x).rep v)))
  rw [sub]
  exact ((S.span f (S.choose f)).onTerm _).symm

/-- The restriction is expressed by elementarity on lists from D.
The map on ordinals is represented by the graph of π on ordinal objects. -/
structure IsLift (e : S.step x y) (j : (S.m x).K → (S.m y).K) : Prop where
  elementary : ∀ n xs, (S.m x).holds n xs ↔ (S.m y).holds n (List.map j xs)
  injective : Function.Injective j
  gamma : j (S.m x).gamma = (S.m y).gamma
  families : ∀ Y, j ((S.m x).family Y) = (S.m y).family ((S.chosen e).image Y)
  domain : ∀ v, (S.m x).ordinary v ↔ (S.m y).ordinary (j v)
  restriction : ∀ n xs, (∀ v ∈ xs, (S.m x).ordinary v) →
    ((S.m x).holdsD n xs ↔ (S.m y).holdsD n (List.map j xs))
  points : ∀ b, j ((S.m x).point b) = (S.m y).point (S.interp e b)
  familyIndex : ∀ a, j ((S.m x).ord ((S.m x).k a)) = (S.m y).ord ((S.m y).k a)
  ordinals : ∀ a, ∃ b, j ((S.m x).ord a) = (S.m y).ord b
  ordinaryIndex : ∀ a b, j ((S.m x).ord a) = (S.m y).ord b →
    j ((S.m x).ord ((S.m x).i a)) = (S.m y).ord ((S.m y).i b)

theorem isLift (e : S.step x y) : S.IsLift e (S.pi e) := by
  let t := S.span e (S.choose e)
  refine ⟨t.elementary,t.injective,t.gamma,t.families,t.domain,t.restriction,?_,
    t.markers,t.ordinals,t.index⟩
  intro b
  rw [← S.points e (S.choose e)]
  exact t.points b

end System

/-- Conditional formal statement. In particular the hypotheses of
System must be realized for the given diagram to apply this result. -/
theorem theorem1_2 (S : System O) :
    (∀ x, (S.reals x).conclusion) ∧
    (∀ {x y} (e : S.step x y) a, (S.pair e a).image = (S.chosen e).image) ∧
    ∃ j : ∀ {x y}, S.step x y → (S.m x).K → (S.m y).K,
      (∀ {x y} (e : S.step x y), S.IsLift e (j e)) ∧
      (∀ x, j (S.refl x) = id) ∧
      (∀ {x y z} (e : S.step x y) (f : S.step y z), j (S.trans e f) = j f ∘ j e) ∧
      (∀ {x y} (e : S.step x y) a, lift (S.m x) (S.m y) (S.pair e a) = j e) :=
  ⟨fun x => (S.reals x).sealed, S.independent, @S.pi, S.isLift,
    S.id_map, S.compose, S.unique_choice⟩

end Sealing.Positive
