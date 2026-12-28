import Sealing.System

/-!
An ordinal prescription, computed without a family map. At the target
remove the shift on the family indiscernibles. The factorization is proved
from two one-universe hull calculations and a comparison on actual ordinals.
-/
namespace Sealing.Positive
universe u
variable {O : Type u} [LT O] {G H : Ground.{u}}

namespace Model
variable (A : Model O G) (s : O → O)

def indexed (t : Code G O) := A.eval (Term.sub id id (A.k ∘ s) t)

/-- Change only the indices in the target's own term model. -/
noncomputable def shift (v : A.K) := A.indexed s (A.rep v)

theorem shift_term (hs : Increasing s) (t : Code G O) :
    A.shift s (A.denote t) = A.indexed s t := by
  apply (A.eqtest _ _).mp
  apply (A.indisc s hs 0 [A.rep (A.denote t),t]).mp
  exact (A.eqtest _ _).mpr (A.rep_eq _)

theorem shift_elementary (hs : Increasing s) (n : Nat) (vs : List A.K) :
    A.holds n vs ↔ A.holds n (vs.map (A.shift s)) := by
  have h := A.indisc s hs n (vs.map A.rep)
  change A.holds n ((vs.map A.rep).map A.denote) ↔
    A.holds n ((vs.map A.rep).map (A.indexed s)) at h
  have eq : A.denote ∘ A.rep = id := funext A.rep_eq
  rw [List.map_map,eq,List.map_id,List.map_map] at h
  exact h

theorem shift_inj (hs : Increasing s) : Function.Injective (A.shift s) := by
  intro v w eq
  exact (A.eqtest v w).mp ((A.shift_elementary s hs 0 [v,w]).mpr ((A.eqtest _ _).mpr eq))

theorem shift_gamma (hs : Increasing s) : A.shift s A.gamma = A.gamma := by
  have h := A.shift_term s hs ⟨0,[],[],[]⟩
  simpa [denote,indexed,Term.sub,A.gammaTerm] using h

theorem shift_point (hs : Increasing s) (b) : A.shift s (A.point b) = A.point b := by
  have h := A.shift_term s hs ⟨2,[],[b],[]⟩
  simpa [denote,indexed,Term.sub,A.pointTerm] using h

theorem shift_ordinary (hs : Increasing s) (v) :
    A.ordinary v ↔ A.ordinary (A.shift s v) := by
  rw [← A.domain, ← A.domain, A.shift_elementary s hs]
  simp only [List.map_cons,List.map_nil,A.shift_gamma s hs]

theorem shift_restrict (hs : Increasing s) (n) (vs : List A.K)
    (hv : ∀ v ∈ vs, A.ordinary v) :
    A.holdsD n vs ↔ A.holdsD n (vs.map (A.shift s)) := by
  have ht : ∀ v ∈ vs.map (A.shift s), A.ordinary v := by
    intro v h
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
    exact (A.shift_ordinary s hs w).mp (hv w hw)
  rw [← A.relativize _ _ hv, ← A.relativize _ _ ht, A.shift_elementary s hs]
  simp only [List.map_cons,A.shift_gamma s hs]
end Model

/-- A cut uses only ordinal actions. The future contains the actions in
all further small extensions, including the trivial extension. -/
structure Cut (J : O → O) where
  future : (O → O) → Prop
  enum : O → O
  strict : Increasing J
  asc : Increasing enum
  exactRange : ∀ a, (∃ i, enum i = a) ↔ ∀ f, future f → ∃ b, J a = f b

structure Successive {J L : O → O} (E : Cut J) (W : Cut L) : Prop where
  step : E.future L
  trans : ∀ f, W.future f → E.future f

namespace Successive
variable {J L : O → O} {E : Cut J} {W : Cut L} (p : Successive E W)
include p

theorem range (a : O) : ∃ b, J (E.enum a) = L (W.enum b) := by
  have av := (E.exactRange _).mp ⟨a,rfl⟩
  obtain ⟨c,hc⟩ := av L p.step
  have hw : ∀ f, W.future f → ∃ b, L c = f b := by
    intro f hf
    rw [← hc]
    exact av f (p.trans f hf)
  obtain ⟨b,hb⟩ := (W.exactRange _).mpr hw
  exact ⟨b,hb.symm ▸ hc⟩

noncomputable def action (a : O) := Classical.choose (p.range a)

theorem align (a) : J (E.enum a) = L (W.enum (p.action a)) :=
  Classical.choose_spec (p.range a)

theorem inc [OrdinalOrder O] : Increasing p.action := by
  intro a b h
  have e := E.strict (E.asc h)
  rw [p.align,p.align] at e
  exact reflects W.asc (reflects W.strict e)
end Successive

/-- The ordinal equation in *one* uncollapsed hull. No interpretation
of parameters in any other universe occurs in this hypothesis. -/
def HullTest (A : Model O G) (a : O → O) : Prop :=
  ∀ t b, A.denote t = A.ord b ↔ A.indexed a t = A.ord (a b)

variable {A : Model O G} {B : Model O H} {p : Pair G H}

/-- Two unary hull tests and the image of the family marker function
in the companion. The last two fields use the same companion sharp. -/
structure HullComparison (w : Span A B p) where
  src : Cut w.left
  tgt : Cut w.right
  arrow : Successive src tgt
  sourceHull : HullTest A src.enum
  targetHull : HullTest B tgt.enum
  kStar : O → O
  leftMarker : ∀ a, w.left (A.k a) = kStar (w.left a)
  rightMarker : ∀ a, w.right (B.k a) = kStar (w.right a)

namespace HullComparison
variable {w : Span A B p} (c : HullComparison w)
noncomputable abbrev s := c.arrow.action

theorem marker (a) :
    w.left (A.k (c.src.enum a)) = w.right (B.k (c.tgt.enum (c.s a))) := by
  rw [c.leftMarker,c.rightMarker,c.arrow.align]

/-- Compare a single ordinal-valued term after applying the two
uncollapse enumerations. The family alignment used here is the range
identity, proved in Range.lean. -/
theorem compare (t : Code G O) (a : O) :
    A.indexed c.src.enum t = A.ord (c.src.enum a) ↔
    B.indexed c.tgt.enum (Term.sub p.image p.point c.s t) = B.ord (c.tgt.enum (c.s a)) := by
  let x := Term.sub id id (A.k ∘ c.src.enum) t
  let y := Term.sub id id (B.k ∘ c.tgt.enum) (Term.sub p.image p.point c.s t)
  let l : Code G O := ⟨3,[],[],[c.src.enum a]⟩
  let r : Code H O := ⟨3,[],[],[c.tgt.enum (c.s a)]⟩
  have hl : A.eval l = A.ord (c.src.enum a) := A.ordTerm _
  have hr : B.eval r = B.ord (c.tgt.enum (c.s a)) := B.ordTerm _
  have eq : (Term.sub (fun z => (p.descent z).star.val)
      (fun b => p.j.point (p.point b).val) w.left) x =
      (Term.sub (fun z => p.j.family z.val) (fun b => p.j.point b.val) w.right) y := by
    have fam : (fun z => p.j.family z.val) ∘ p.image =
        (fun z => (p.descent z).star.val) := funext p.align
    have ord : w.left ∘ (A.k ∘ c.src.enum) =
        w.right ∘ (B.k ∘ c.tgt.enum) ∘ c.s := funext c.marker
    simp only [x,y,Term.sub,List.map_map,List.map_id,
      Function.id_comp,fam,ord]
    <;> rfl
  have arg : (Term.sub (fun z => (p.descent z).star.val)
      (fun b => p.j.point (p.point b).val) w.left) l =
      (Term.sub (fun z => p.j.family z.val) (fun b => p.j.point b.val) w.right) r := by
    simp [l,r,Term.sub,c.arrow.align,s]
  change A.eval x = _ ↔ B.eval y = _
  rw [← hl, ← hr, ← A.eqtest, ← B.eqtest]
  change A.holds 0 ([x,l].map A.eval) ↔ B.holds 0 ([y,r].map B.eval)
  rw [w.source,w.target]
  simp only [List.map_cons,List.map_nil,eq,arg]

theorem transport (t : Code G O) (a : O) :
    A.denote t = A.ord a ↔
    B.indexed c.s (p.sub t) = B.ord (c.s a) := by
  rw [c.sourceHull, c.compare, ← c.targetHull]
  unfold Model.indexed Pair.sub Model.denote
  simp only [Function.comp_apply,Term.sub,List.map_map,List.map_id]

theorem factor [OrdinalOrder O] (a : O) :
    B.shift c.s (lift A B p (A.ord a)) = B.ord (c.s a) := by
  unfold lift
  rw [B.shift_term _ c.arrow.inc]
  exact (c.transport _ _).mp (A.rep_eq _)
end HullComparison
end Sealing.Positive
