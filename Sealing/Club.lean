import Sealing.Order

/-!
Uniqueness of a club diagram, then uniqueness of the resulting marker
positions by comparison of predecessor presentations. The ambient order
admits countable suprema, as for ordinals in the comparison universe.
-/
namespace Sealing

universe u v
variable {O : Type u} [LT O]

def SupOf (s : Nat → O) (b : O) : Prop :=
  ∀ x, x < b ↔ ∃ n, x < s n

class CountableSup (O : Type u) [LT O] : Prop where
  exists_sup : ∀ s : Nat → O, ∃ b, SupOf s b

structure Club (c : O → Prop) : Prop where
  unbounded : ∀ x, ∃ b, c b ∧ x < b
  closed : ∀ s b, (∀ n, c (s n)) → SupOf s b → c b

variable [OrdinalOrder O] [CountableSup O]

/-- Alternating choices yield a common point above any given bound. -/
theorem common_point {c d : O → Prop} (hc : Club c) (hd : Club d) (x : O) :
    ∃ b, (c b ∧ d b) ∧ x < b := by
  let f := fun a => Classical.choose (hc.unbounded a)
  let g := fun a => Classical.choose (hd.unbounded a)
  have hf : ∀ a, c (f a) ∧ a < f a := fun a => Classical.choose_spec (hc.unbounded a)
  have hg : ∀ a, d (g a) ∧ a < g a := fun a => Classical.choose_spec (hd.unbounded a)
  let s : Nat → O := Nat.rec (f x) (fun _ b => f (g b))
  have hs : ∀ n, c (s n) := by
    intro n
    cases n with
    | zero => exact (hf x).1
    | succ n => exact (hf (g (s n))).1
  obtain ⟨b, hb⟩ := CountableSup.exists_sup s
  have hgb : SupOf (g ∘ s) b := by
    intro z
    rw [hb]
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨n, OrdinalOrder.trans hn (hg (s n)).2⟩
    · rintro ⟨n, hn⟩
      exact ⟨n+1, OrdinalOrder.trans hn (hf (g (s n))).2⟩
  exact ⟨b, ⟨hc.closed _ b hs hb,
    hd.closed _ b (fun n => (hg (s n)).1) hgb⟩, (hb x).mpr ⟨0, (hf x).2⟩⟩

/-- Each test can read a finite prefix of a strictly increasing sequence.
The argument needs only invariance of the resulting truth value. -/
def Realized {T : Type v} (truth : T → (Nat → O) → Prop) (q : T → Prop) : Prop :=
  ∃ c : O → Prop, Club c ∧ ∀ s : Nat → O, (∀ n, c (s n)) →
    (∀ n, s n < s (n+1)) → ∀ p, q p ↔ truth p s

theorem unique_diagram {T : Type v} {truth : T → (Nat → O) → Prop} {q q' : T → Prop}
    (h : Realized truth q) (h' : Realized truth q') (start : O) :
    q = q' := by
  obtain ⟨c, hc, test⟩ := h
  obtain ⟨d, hd, test'⟩ := h'
  let f := fun a => Classical.choose (common_point hc hd a)
  have hf : ∀ a, (c (f a) ∧ d (f a)) ∧ a < f a :=
    fun a => Classical.choose_spec (common_point hc hd a)
  let s : Nat → O := Nat.rec (f start) (fun _ b => f b)
  have both : ∀ n, c (s n) ∧ d (s n) := by
    intro n
    cases n with
    | zero => exact (hf start).1
    | succ n => exact (hf (s n)).1
  have inc : ∀ n, s n < s (n+1) := fun n => (hf (s n)).2
  funext p
  exact propext ((test s (fun n => (both n).1) inc p).trans
    (test' s (fun n => (both n).2) inc p).symm)

/-- A test is for example syntax together with the complete tuple of
target base parameters. For each index a the bounded terms include the
marker itself. The order of terms is computed from the diagram. -/
structure Presentation (O : Type u) where
  Test : Type v
  truth : Test → (Nat → O) → Prop
  Term : O → Type v
  root : (a : O) → Term a
  pred : (Test → Prop) → (a : O) → Term a → Term a → Prop

namespace Presentation

variable (P : Presentation O)

def AtPosition (q : P.Test → Prop) (a b : O) : Prop :=
  ∃ rank : P.Term a → O, Positions (P.pred q a) rank ∧ rank (P.root a) = b

theorem agree {q q' : P.Test → Prop} {a b b' : O}
    (r : Realized P.truth q) (r' : Realized P.truth q')
    (p : P.AtPosition q a b) (p' : P.AtPosition q' a b') : b = b' := by
  have eq := unique_diagram r r' a
  subst q'
  obtain ⟨f, hf, ef⟩ := p
  obtain ⟨g, hg, eg⟩ := p'
  exact ef.symm.trans ((positions_unique hf hg _).trans eg)

end Presentation
end Sealing
