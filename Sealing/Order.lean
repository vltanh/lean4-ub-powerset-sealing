import Std

/-!
The two models have a common well-ordered domain of ordinal indices. It can
be a bounded fragment in a larger metatheory. The proofs require neither
cardinal arithmetic nor a choice of a particular notation for ordinals.
-/
namespace Sealing

universe u v

class OrdinalOrder (O : Type u) [LT O] : Prop where
  wf : WellFounded ((· < ·) : O → O → Prop)
  irrefl : ∀ a : O, ¬ a < a
  trans : ∀ {a b c : O}, a < b → b < c → a < c
  tri : ∀ a b : O, a < b ∨ a = b ∨ b < a

variable {O : Type u} [LT O] [OrdinalOrder O]

def Increasing (f : O → O) : Prop := ∀ ⦃a b⦄, a < b → f a < f b

theorem byPred {a b : O} (h : ∀ t, t < a ↔ t < b) : a = b := by
  rcases OrdinalOrder.tri a b with hlt | heq | hgt
  · exact False.elim (OrdinalOrder.irrefl a ((h a).mpr hlt))
  · exact heq
  · exact False.elim (OrdinalOrder.irrefl b ((h b).mp hgt))

theorem reflects {f : O → O} (h : Increasing f) {a b} (p : f a < f b) : a < b := by
  rcases OrdinalOrder.tri a b with lt | rfl | gt
  · exact lt
  · exact False.elim (OrdinalOrder.irrefl _ p)
  · exact False.elim (OrdinalOrder.irrefl _ (OrdinalOrder.trans p (h gt)))

/-- A quotient order is represented by ordinal positions. Duplicates are allowed. -/
def Positions {T : Type v} (r : T → T → Prop) (p : T → O) : Prop :=
  ∀ x t, t < p x ↔ ∃ y, r y x ∧ p y = t

/-- Positions are unique, even if the presentation is redundant. -/
theorem positions_unique {T : Type v} {r : T → T → Prop} {p q : T → O}
    (hp : Positions r p) (hq : Positions r q) (x : T) : p x = q x := by
  suffices ∀ a : O, ∀ z, p z = a → p z = q z from this (p x) x rfl
  intro a
  have w : WellFounded ((· < ·) : O → O → Prop) := OrdinalOrder.wf
  induction a using w.induction with
  | h a ih =>
    intro z hz
    apply byPred
    intro t
    rw [hp, hq]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hlt : p y < p z := (hp z _).mpr ⟨y, hy, rfl⟩
      exact ⟨y, hy, (ih (p y) (hz ▸ hlt) y rfl).symm⟩
    · rintro ⟨y, hy, rfl⟩
      have hlt : p y < p z := (hp z _).mpr ⟨y, hy, rfl⟩
      exact ⟨y, hy, ih (p y) (hz ▸ hlt) y rfl⟩

theorem increasing_onto_id {r : O → O} (inc : Increasing r)
    (onto : ∀ y, ∃ x, r x = y) (a : O) : r a = a := by
  have hr : Positions (· < ·) r := by
    intro x t
    constructor
    · intro lt
      obtain ⟨y, rfl⟩ := onto t
      exact ⟨y, reflects inc lt, rfl⟩
    · rintro ⟨y, h, rfl⟩
      exact inc h
  have hi : Positions (· < ·) (fun x : O => x) := by
    intro x t
    exact ⟨fun lt => ⟨t, lt, rfl⟩, by rintro ⟨y, lt, rfl⟩; exact lt⟩
  exact positions_unique hr hi a

/-- Left continuity at a nonzero limit, in the only form needed. -/
def ContinuousAt (f : O → O) (n : O) : Prop :=
  ∀ t, t < f n → ∃ a, a < n ∧ t < f a

/-- Order preservation alone admits a shift past any designated index. -/
def shift [DecidableLT O] (next : O → O) (cut x : O) : O :=
  if x < cut then x else next x

theorem shift_example [DecidableLT O]
    (next : O → O) (inc : Increasing next) (up : ∀ x, x < next x) (cut : O) :
    Increasing (shift next cut) ∧ (∀ x, x < cut → shift next cut x = x) ∧
    ¬ ∃ x, shift next cut x = cut := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b h
    unfold shift
    by_cases hb : b < cut
    · rw [if_pos hb, if_pos (OrdinalOrder.trans h hb)]
      exact h
    · rw [if_neg hb]
      split
      · exact OrdinalOrder.trans h (up b)
      · exact inc h
  · intro x hx
    exact if_pos hx
  · rintro ⟨x, hx⟩
    unfold shift at hx
    split at hx
    · rename_i lt
      exact OrdinalOrder.irrefl cut (hx ▸ lt)
    · rename_i hn
      exact hn (hx ▸ up x)

/-- Even pointwise agreement on a whole final segment of indices, as
well as an initial segment, leaves room for a non-surjective map. -/
theorem bounded_shift [DecidableLT O] (next : O → O) (inc : Increasing next)
    (up : ∀ x, x < next x) {cut stop : O} (lt : cut < stop)
    (limit : ∀ x, x < stop → next x < stop) :
    ∃ r : O → O, Increasing r ∧ (∀ x, x < cut → r x = x) ∧
      (∀ x, ¬ x < stop → r x = x) ∧ r cut = next cut ∧ ¬ ∃ x, r x = cut := by
  let r := fun x => if x < stop then shift next cut x else x
  obtain ⟨ir, low, skips⟩ := shift_example next inc up cut
  refine ⟨r, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    unfold r
    by_cases hb : b < stop
    · rw [if_pos hb, if_pos (OrdinalOrder.trans hab hb)]
      exact ir hab
    · rw [if_neg hb]
      split
      · rename_i ha
        have h : shift next cut a < stop := by
          unfold shift
          split
          · exact ha
          · exact limit a ha
        rcases OrdinalOrder.tri b stop with p | p | p
        · exact False.elim (hb p)
        · exact p.symm ▸ h
        · exact OrdinalOrder.trans h p
      · exact hab
  · intro x hx
    exact (if_pos (OrdinalOrder.trans hx lt)).trans (low _ hx)
  · intro x hx
    exact if_neg hx
  · unfold r shift
    rw [if_pos lt, if_neg (OrdinalOrder.irrefl cut)]
  · rintro ⟨x, hx⟩
    unfold r at hx
    split at hx
    · exact skips ⟨x, hx⟩
    · rename_i hn
      exact hn (hx.symm ▸ lt)

end Sealing
