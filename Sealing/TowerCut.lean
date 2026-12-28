import Sealing.Order

/-! Last step of the ordinal calculation in Appendix T. We distinguish
the order on conditions from inclusion, and allow distinct forcings
and filters in the different tower ultrapowers. -/
namespace Sealing.Positive
universe u
variable {O P : Type u} [LT O]

/-- The order-type test in the auxiliary forcing. Every condition can
be put in a generic (in a further universe). Subgenerics supplied by
the amalgamation argument have smaller union order types. -/
structure AuxForcing (P O : Type u) [LT O] where
  Generic : Type u
  inside : P → P → Prop
  meets : Generic → P → Prop
  ot : Generic → O → O
  sub : ∀ p q, inside p q → ∀ H, meets H q → ∃ G,
    meets G p ∧ ∀ b t, (¬ ot G b < t) → ¬ ot H b < t

def AuxForcing.forces (A : AuxForcing P O) (p : P) (b t : O) :=
  ∀ H, A.meets H p → ¬ A.ot H b < t

theorem AuxForcing.monotone (A : AuxForcing P O) (p q : P) (b t : O)
    (i : A.inside p q) (h : A.forces p b t) : A.forces q b t := by
  intro H hq
  obtain ⟨G,hg,small⟩ := A.sub _ _ i H hq
  exact small b t (h G hg)

/-- A cut at one height. The truth lemma, elementarity on the
forcing relation and cofinal inclusion of images in the canonical
filter are separate hypotheses. -/
structure TowerCut (A : AuxForcing P O) where
  Q : Type u
  B : AuxForcing Q O
  J : O → O
  lift : P → Q
  H : B.Generic
  covers : ∀ p, ∃ q, B.meets H q ∧ B.inside (lift p) q
  up : ∀ p b a, A.forces p b a → B.forces (lift p) (J b) (J a)
  reflect : ∀ b a, (∃ q, B.forces q (J b) (J a)) → ∃ p, A.forces p b a
  truth : ∀ b a, (¬ B.ot H (J b) < J a) →
    ∃ q, B.meets H q ∧ B.forces q (J b) (J a)

variable {A : AuxForcing P O}

theorem TowerCut.cut (d : TowerCut A) (b a : O)
    (e : d.B.ot d.H (d.J b) = b) :
    (¬ b < d.J a) ↔ ∃ p, A.forces p b a := by
  constructor
  · intro h
    obtain ⟨q,_,hq⟩ := d.truth b a (by rwa [e])
    exact d.reflect b a ⟨q,hq⟩
  · rintro ⟨p,hp⟩
    obtain ⟨q,hq,inc⟩ := d.covers p
    have h := d.B.monotone _ _ _ _ inc (d.up _ _ _ hp) d.H hq
    rwa [e] at h

/-- Vary the auxiliary height with the comparison bound, keeping
the actions of the two given towers fixed. -/
theorem invariant_ordinals [OrdinalOrder O] (f g : O → O)
    (compare : ∀ b, ∃ (P : Type u) (A : AuxForcing P O) (d e : TowerCut A),
      d.J = f ∧ e.J = g ∧ d.B.ot d.H (d.J b) = b ∧ e.B.ot e.H (e.J b) = b) :
    f = g := by
  funext a
  apply Sealing.byPred
  intro b
  obtain ⟨_,_,d,e,hf,hg,hd,he⟩ := compare b
  rw [← hf, ← hg]
  have h := (d.cut b a hd).trans (e.cut b a he).symm
  exact ⟨fun l => Classical.byContradiction (fun r => (h.mpr r) l),
    fun r => Classical.byContradiction (fun l => (h.mp l) r)⟩

end Sealing.Positive
