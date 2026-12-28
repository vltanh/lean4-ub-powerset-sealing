import Sealing.Normalization

/-!
Question 1.20 with the increasing-indiscernible convention.

The relation below is specified before the lift, using an ordinal rule,
interpretations of points, set-level ordinary definitions, and a self-map
of the target. It contains no source family values and no proposed lift.
The graph theorem proves existence, uniqueness and equality on every
ordinary element. All model and forcing inputs remain explicit.
-/
namespace Sealing.Positive
universe u
variable {O : Type u} [LT O] {G H : Ground.{u}} {A : Model O G} {B : Model O H}

namespace Model
abbrev D (A : Model O G) := { x : A.K // A.ordinary x }

/-- Codes use the ordinary generator, finitely many interpreted
pointclass members, and actual ordinals including the level. -/
def named (A : Model O G) (v : A.K) (n : Nat) (bs : List (UB G)) (os : List O) :=
  A.holdsD (n+1) (v :: A.gamma :: (bs.map A.point ++ os.map A.ord))

structure OrdinarySyntax (A : Model O G) : Prop where
  gamma : A.ordinary A.gamma
  ord : ∀ a, A.ordinary (A.ord a)
  ordInj : Function.Injective A.ord
  order : ∀ a b, A.holdsD 0 [A.ord a,A.ord b] ↔ a < b
  inc : Increasing A.i
  covers : ∀ v : A.D, ∃ n bs os, A.named v.val n bs os
  unique : ∀ n bs os v t, A.named v n bs os → A.named t n bs os → v = t

/-- The unnormalized prescription on all ordinary elements. -/
def Raw (A : Model O G) (B : Model O H) (b : UB G → UB H) (s : O → O)
    (x : A.D) (y : B.K) :=
  ∀ n bs os, A.named x.val n bs os → B.named y n (bs.map b) (os.map s)

/-- A partial inverse on the target only. Totality is a theorem. -/
def Rule (A : Model O G) (B : Model O H) (b : UB G → UB H) (s : O → O)
    (x : A.D) (y : B.D) := A.Raw B b s x (B.shift s y.val)

theorem raw_unique (ha : A.OrdinarySyntax) (hb : B.OrdinarySyntax)
    {b : UB G → UB H} {s : O → O} {x : A.D} {y z}
    (h : A.Raw B b s x y) (k : A.Raw B b s x z) : y = z := by
  obtain ⟨n,bs,os,u⟩ := ha.covers x
  exact hb.unique _ _ _ _ _ (h n bs os u) (k n bs os u)

theorem rule_unique (ha : A.OrdinarySyntax) (hb : B.OrdinarySyntax)
    {b : UB G → UB H} {s : O → O} (hs : Increasing s) {x : A.D} {y z}
    (h : A.Rule B b s x y) (k : A.Rule B b s x z) : y = z :=
  Subtype.ext (B.shift_inj s hs (raw_unique ha hb h k))

end Model

variable [OrdinalOrder O]
namespace HullComparison
variable {p : Pair G H} {w : Span A B p} (c : HullComparison w)

/-- Equality of the unnormalized substitution with the shifted lift
on all parameters, including arbitrary ordinals. -/
theorem raw (ha : A.OrdinarySyntax) (x : A.D) :
    A.Raw B p.point c.s x (B.shift c.s (lift A B p x.val)) := by
  intro n bs os hn
  let vs := x.val :: A.gamma :: (bs.map A.point ++ os.map A.ord)
  have typed : ∀ v ∈ vs, A.ordinary v := by
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact x.property
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ha.gamma
    rcases List.mem_append.mp hv with h | h
    · obtain ⟨b,_,rfl⟩ := List.mem_map.mp h
      exact A.inD b
    · obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
      exact ha.ord a
  have typed' : ∀ v ∈ vs.map (lift A B p), B.ordinary v := by
    intro v hv
    obtain ⟨a,h,rfl⟩ := List.mem_map.mp hv
    exact (w.domain a).mp (typed a h)
  have tr := (B.shift_restrict c.s c.arrow.inc (n+1) _ typed').mp
    ((w.restriction (n+1) vs typed).mp hn)
  have hp : B.shift c.s ∘ lift A B p ∘ A.point = B.point ∘ p.point := by
    funext b
    simp only [Function.comp_apply,w.points,B.shift_point _ c.arrow.inc]
  have ho : B.shift c.s ∘ lift A B p ∘ A.ord = B.ord ∘ c.s := funext c.factor
  simp only [vs,List.map_cons,List.map_append,List.map_map,w.gamma,
    B.shift_gamma _ c.arrow.inc,hp,ho] at tr
  simpa only [Model.named,List.map_map] using tr

theorem graph (ha : A.OrdinarySyntax) (hb : B.OrdinarySyntax) (x : A.D) (y : B.D) :
    A.Rule B p.point c.s x y ↔ y.val = lift A B p x.val := by
  constructor
  · intro h
    exact B.shift_inj _ c.arrow.inc (Model.raw_unique ha hb h (c.raw ha x))
  · intro h
    unfold Model.Rule
    rw [h]
    exact c.raw ha x

end HullComparison

namespace System
variable (S : System O) {x y z : S.X}

/-- An extension of the data by syntax and individual hull computations,
without a supplied family lift or ordinary comparison. -/
structure Inputs where
  syntaxD : ∀ x, (S.m x).OrdinarySyntax
  hull : ∀ {x y} (e : S.step x y) a, HullComparison (S.span e a)

/-- One ordinary rule for each choice of local tower. -/
def Prescribed (I : S.Inputs) (e : S.step x y) (a : S.Aux e)
    (v : (S.m x).D) (t : (S.m y).D) :=
  (S.m x).Rule (S.m y) (S.interp e) (I.hull e a).s v t

variable (I : S.Inputs)

theorem full_graph (e : S.step x y) (a : S.Aux e) (v : (S.m x).D) (t : (S.m y).D) :
    S.Prescribed I e a v t ↔ t.val = S.pi e v.val := by
  unfold Prescribed
  rw [← S.points e a, (I.hull e a).graph (I.syntaxD _) (I.syntaxD _), S.unique_choice]

theorem total (e : S.step x y) (v : (S.m x).D) :
    ∃ t, ∀ a, S.Prescribed I e a v t :=
  ⟨⟨S.pi e v.val, ((S.isLift e).domain _).mp v.property⟩,
    fun a => (S.full_graph I e a v _).mpr rfl⟩

/-- Select the ordinary value by its defining rule. -/
noncomputable def d (e : S.step x y) (v : (S.m x).D) : (S.m y).D :=
  Classical.choose (S.total I e v)

theorem restricts (e : S.step x y) (v : (S.m x).D) :
    (S.d I e v).val = S.pi e v.val :=
  (S.full_graph I e (S.choose e) v _).mp (Classical.choose_spec (S.total I e v) _)

theorem prescribed_iff (e : S.step x y) (a : S.Aux e) (v : (S.m x).D) (t : (S.m y).D) :
    S.Prescribed I e a v t ↔ t = S.d I e v := by
  rw [S.full_graph I e a, ← S.restricts I]
  exact ⟨Subtype.ext,fun h => congrArg Subtype.val h⟩

theorem ordinary_id (x : S.X) : S.d I (S.refl x) = id := by
  funext v
  apply Subtype.ext
  rw [S.restricts,S.id_map]
  rfl

theorem ordinary_compose (e : S.step x y) (f : S.step y z) :
    S.d I (S.trans e f) = S.d I f ∘ S.d I e := by
  funext v
  apply Subtype.ext
  rw [Function.comp_apply, S.restricts I (S.trans e f), S.restricts I f, S.restricts I e, S.compose e f]
  rfl

theorem ordinary_elementary (e : S.step x y) (n) (vs : List (S.m x).D) :
    (S.m x).holdsD n (vs.map Subtype.val) ↔
    (S.m y).holdsD n ((vs.map (S.d I e)).map Subtype.val) := by
  have ht : ∀ v ∈ vs.map Subtype.val, (S.m x).ordinary v := by
    intro v hv
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hv
    exact a.property
  have eq : Subtype.val ∘ S.d I e = S.pi e ∘ Subtype.val := funext (S.restricts I e)
  rw [(S.isLift e).restriction _ _ ht, List.map_map, List.map_map,eq]

/-- The indices are the actual ordinal values of the lift. -/
noncomputable def indexMap (e : S.step x y) (a : O) :=
  Classical.choose ((S.isLift e).ordinals a)

omit [OrdinalOrder O] in
theorem ordinal_image (e : S.step x y) (a : O) :
    S.pi e ((S.m x).ord a) = (S.m y).ord (S.indexMap e a) :=
  Classical.choose_spec ((S.isLift e).ordinals a)

omit [OrdinalOrder O] in
include I in
theorem index_increasing (e : S.step x y) : Increasing (S.indexMap e) := by
  intro a b hab
  have h := ((S.isLift e).restriction 0 [(S.m x).ord a,(S.m x).ord b] (by
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl <;> exact (I.syntaxD x).ord _)).mp
    (((I.syntaxD x).order a b).mpr hab)
  simp only [List.map_cons,List.map_nil] at h
  rw [S.ordinal_image e a,S.ordinal_image e b] at h
  exact ((I.syntaxD y).order _ _).mp h

theorem action (e : S.step x y) (a : O) :
    (S.d I e ⟨(S.m x).ord ((S.m x).i a),(I.syntaxD x).ord _⟩).val =
      (S.m y).ord ((S.m y).i (S.indexMap e a)) := by
  rw [S.restricts]
  exact (S.isLift e).ordinaryIndex _ _ (S.ordinal_image e a)

theorem ordinary_points (e : S.step x y) (b) :
    (S.d I e ⟨(S.m x).point b,(S.m x).inD b⟩).val = (S.m y).point (S.interp e b) := by
  rw [S.restricts]
  exact (S.isLift e).points b


/-- The auxiliary rule, which does not refer even to the target shift,
already has a lift. No coherence across different auxiliary heights is
required for this pairwise assertion. -/
theorem unnormalized (e : S.step x y) (a : S.Aux e) :
    ∃ f : (S.m x).K → (S.m y).K,
      (∀ n vs, (S.m x).holds n vs ↔ (S.m y).holds n (vs.map f)) ∧
      (∀ b, f ((S.m x).point b) = (S.m y).point (S.interp e b)) ∧
      (∀ v : (S.m x).D, ∀ u, (S.m x).Raw (S.m y) (S.interp e) (I.hull e a).s v u ↔
        u = f v.val) := by
  let c := I.hull e a
  let k := S.span e a
  refine ⟨(S.m y).shift c.s ∘ lift _ _ (S.pair e a),?_,?_,?_⟩
  · intro n vs
    rw [k.elementary, (S.m y).shift_elementary c.s c.arrow.inc, List.map_map]
  · intro b
    rw [Function.comp_apply,k.points,(S.m y).shift_point _ c.arrow.inc,S.points e a]
  · intro v u
    have raw := c.raw (I.syntaxD _) v
    rw [← S.points e a]
    exact ⟨fun h => Model.raw_unique (I.syntaxD _) (I.syntaxD _) h raw,fun h => h.symm ▸ raw⟩

/-- The graph identifies the whole ordinary map for each choice.
The explicit order clause refers to the ordinary generating markers. -/
structure FullSealing (I : S.Inputs) (R : ∀ x, RealData (S.g x))
    (d : ∀ {x y}, S.step x y → (S.m x).D → (S.m y).D)
    (π : ∀ {x y}, S.step x y → (S.m x).K → (S.m y).K) : Prop where
  models : ∀ x, (R x).conclusion
  prescribed : ∀ {x y} (e : S.step x y) a v t, S.Prescribed I e a v t ↔ t = d e v
  ordinary : ∀ {x y} (e : S.step x y) n (vs : List (S.m x).D),
    (S.m x).holdsD n (vs.map Subtype.val) ↔ (S.m y).holdsD n ((vs.map (d e)).map Subtype.val)
  interpretation : ∀ {x y} (e : S.step x y) b,
    (d e ⟨(S.m x).point b,(S.m x).inD b⟩).val = (S.m y).point (S.interp e b)
  increasing : ∀ {x y} (e : S.step x y), ∃ r : O → O, Increasing r ∧
    Increasing ((S.m y).i ∘ r) ∧
    ∀ a, (d e ⟨(S.m x).ord a,(I.syntaxD x).ord _⟩).val = (S.m y).ord (r a) ∧
      (d e ⟨(S.m x).ord ((S.m x).i a),(I.syntaxD x).ord _⟩).val = (S.m y).ord ((S.m y).i (r a))
  family : ∀ {x y} (e : S.step x y), S.IsLift e (π e)
  extendsD : ∀ {x y} (e : S.step x y) (v : (S.m x).D), (d e v).val = π e v.val
  identityD : ∀ x, d (S.refl x) = id
  identityK : ∀ x, π (S.refl x) = id
  composeD : ∀ {x y z} (e : S.step x y) (f : S.step y z), d (S.trans e f) = d f ∘ d e
  composeK : ∀ {x y z} (e : S.step x y) (f : S.step y z), π (S.trans e f) = π f ∘ π e

end System

/-- Conditional form of Theorem 1.1, on any given diagram. In particular
no assumption on which arrows are collapses occurs in this statement. -/
theorem question1_20 (S : System O) (I : S.Inputs) (R : ∀ x, RealData (S.g x)) :
    ∃ d π, S.FullSealing I R d π := by
  refine ⟨fun {_ _} e => S.d I e, @S.pi, fun x => (R x).sealed, S.prescribed_iff I,
    S.ordinary_elementary I, S.ordinary_points I, ?_, S.isLift, S.restricts I,
    S.ordinary_id I, S.id_map, S.ordinary_compose I, S.compose⟩
  intro x y e
  have inc := S.index_increasing I e
  refine ⟨S.indexMap e,inc,fun _ _ h => (I.syntaxD y).inc (inc h),fun a => ⟨?_,S.action I e a⟩⟩
  exact (S.restricts I e _).trans (S.ordinal_image e a)

end Sealing.Positive
