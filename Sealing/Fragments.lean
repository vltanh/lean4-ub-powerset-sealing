import Sealing.System

/-! Restriction to any named fragment of the Berkeley family model.
The ambient normalized substitution is chosen before a particular
definition of a family collection is selected. Names for the collection
are given by uniform terms. No elementarity of its restriction is input. -/
namespace Sealing.Positive
universe u
variable {O : Type u} [LT O] {S : System O} {x y z : S.X}

/-- A submodel L(A_i,Γ) defined from a named collection A_i.
The three tests are the formula numbers for membership in the
collection, the domain, and each relativized formula. -/
structure Slice (S : System O) where
  tag : Nat
  entry : ∀ x, Family (S.g x) → Prop
  domain : ∀ x, (S.m x).K → Prop
  truth : ∀ x, Nat → List (S.m x).K → Prop
  memCode : Nat
  domCode : Nat
  relCode : Nat → Nat
  contains : ∀ x v, (S.m x).ordinary v → domain x v
  memberTest : ∀ x a, entry x a ↔ (S.m x).holds memCode
    [(S.m x).denote ⟨tag,[],[],[]⟩,(S.m x).family a]
  domainTest : ∀ x v, domain x v ↔ (S.m x).holds domCode
    [(S.m x).denote ⟨tag,[],[],[]⟩,(S.m x).gamma,v]
  relative : ∀ x n vs, (∀ v ∈ vs, domain x v) → (truth x n vs ↔
    (S.m x).holds (relCode n) ((S.m x).denote ⟨tag,[],[],[]⟩ :: (S.m x).gamma :: vs))

namespace Slice
variable (C : Slice S)

def name (x) := (S.m x).denote ⟨C.tag,[],[],[]⟩

theorem preserveName (e : S.step x y) : S.pi e (C.name x) = C.name y := by
  exact (S.span e (S.choose e)).onTerm ⟨C.tag,[],[],[]⟩

theorem preserveEntry (e : S.step x y) (a) :
    C.entry x a ↔ C.entry y ((S.chosen e).image a) := by
  rw [C.memberTest, C.memberTest, (S.isLift e).elementary]
  simp only [List.map_cons, List.map_nil, (S.isLift e).families]
  rw [show S.pi e ((S.m x).denote ⟨C.tag,[],[],[]⟩) = _ from C.preserveName e]
  rfl

theorem preserveDomain (e : S.step x y) (v) :
    C.domain x v ↔ C.domain y (S.pi e v) := by
  rw [C.domainTest, C.domainTest, (S.isLift e).elementary]
  simp only [List.map_cons, List.map_nil, (S.isLift e).gamma]
  rw [show S.pi e ((S.m x).denote ⟨C.tag,[],[],[]⟩) = _ from C.preserveName e]
  rfl

abbrev Obj (x) := {v // C.domain x v}

noncomputable def map (e : S.step x y) (v : C.Obj x) : C.Obj y :=
  ⟨S.pi e v.val,(C.preserveDomain e _).mp v.property⟩

noncomputable def ordinaryIn (x) (v : {t // (S.m x).ordinary t}) : C.Obj x :=
  ⟨v.val,C.contains x _ v.property⟩

theorem restricts (e : S.step x y) (v : {t // (S.m x).ordinary t}) :
    (C.map e (C.ordinaryIn x v)).val = S.pi e v.val := rfl

theorem elementary (e : S.step x y) (n) (vs : List (C.Obj x)) :
    C.truth x n (vs.map Subtype.val) ↔
    C.truth y n ((vs.map (C.map e)).map Subtype.val) := by
  have typed : ∀ (w) (l : List (C.Obj w)) v, v ∈ l.map Subtype.val → C.domain w v := by
    intro w l v hv
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hv
    exact u.property
  rw [C.relative x _ _ (typed x _), C.relative y _ _ (typed y _), (S.isLift e).elementary]
  simp only [List.map_cons, (S.isLift e).gamma, List.map_map]
  rw [show S.pi e ((S.m x).denote ⟨C.tag,[],[],[]⟩) = _ from C.preserveName e]
  rfl

theorem identity (x) : C.map (S.refl x) = id := by
  funext v
  apply Subtype.ext
  change S.pi (S.refl x) v.val = v.val
  rw [S.id_map]
  rfl

theorem compose (e : S.step x y) (f : S.step y z) :
    C.map (S.trans e f) = C.map f ∘ C.map e := by
  funext v
  apply Subtype.ext
  change S.pi (S.trans e f) v.val = S.pi f (S.pi e v.val)
  rw [S.compose]
  rfl

end Slice

/-- The same ordinary map works simultaneously on every slice. -/
theorem simultaneous_lifts (S : System O) :
    ∀ C : Slice S,
    (∀ x, C.map (S.refl x) = id) ∧
    (∀ {x y z} (e : S.step x y) (f : S.step y z), C.map (S.trans e f) = C.map f ∘ C.map e) ∧
    (∀ {x y} (e : S.step x y) a, C.entry x a ↔ C.entry y ((S.chosen e).image a)) ∧
    (∀ {x y} (e : S.step x y) n (vs : List (C.Obj x)),
      C.truth x n (vs.map Subtype.val) ↔ C.truth y n ((vs.map (C.map e)).map Subtype.val)) ∧
    (∀ {x y} (e : S.step x y) v, (C.map e (C.ordinaryIn x v)).val = S.pi e v.val) :=
  fun C => ⟨C.identity,C.compose,C.preserveEntry,C.elementary,C.restricts⟩

end Sealing.Positive
