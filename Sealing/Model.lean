import Sealing.Order

/-!
Two-sorted first-order fragment of the comparison. Object variables stand
for sets. Ordinal variables use a common external order. The atomic tests
are definable in the intended models. In particular 'codes' means a real
codes an ordinal, with node 0 at the top and unused nodes isolated.
-/
namespace Sealing

universe u v w
variable {O : Type u} [LT O]

structure World (O : Type u) [LT O] where
  Obj : Type v
  bits : Obj → Nat → Nat → Prop
  codes : Obj → O → Prop
  entry : Obj → O → O → Prop
  omegaOne : O
  countable : ∀ a, (∃ x, codes x a) ↔ a < omegaOne
  sound : ∀ x a, codes x a → ∃ rank : Nat → O, Positions (bits x) rank ∧ rank 0 = a

/-- Variables of each sort have their own de Bruijn indices. -/
inductive Formula where
  | lt (a b : Nat)
  | bit (x i j : Nat)
  | code (x a : Nat)
  | app (x a b : Nat)
  | implies (φ ψ : Formula)
  | allOrd (φ : Formula)
  | exOrd (φ : Formula)
  | exSet (φ : Formula)

def push {A : Type v} (x : A) (s : Nat → A) : Nat → A
  | 0 => x
  | n+1 => s n

def Formula.holds (M : World O) (xs : Nat → M.Obj) (os : Nat → O) : Formula → Prop
  | .lt a b => os a < os b
  | .bit x i j => M.bits (xs x) i j
  | .code x a => M.codes (xs x) (os a)
  | .app x a b => M.entry (xs x) (os a) (os b)
  | .implies φ ψ => φ.holds M xs os → ψ.holds M xs os
  | .allOrd φ => ∀ a, φ.holds M xs (push a os)
  | .exOrd φ => ∃ a, φ.holds M xs (push a os)
  | .exSet φ => ∃ x, φ.holds M (push x xs) os

variable {M : World.{u,v} O} {N : World.{u,w} O}

structure Elementary (M : World.{u,v} O) (N : World.{u,w} O) where
  setMap : M.Obj → N.Obj
  ordMap : O → O
  transfer : ∀ (φ : Formula) xs os, φ.holds M xs os ↔
    φ.holds N (setMap ∘ xs) (ordMap ∘ os)

namespace Elementary

variable (j : Elementary M N)

/-- The particular internal graph we need will provide an object. -/
theorem monotone (s : M.Obj) : Increasing j.ordMap := by
  intro a b h
  exact (j.transfer (.lt 0 1) (fun _ => s) (push a (fun _ => b))).mp h

theorem app (s : M.Obj) (a b : O) (h : M.entry s a b) :
    N.entry (j.setMap s) (j.ordMap a) (j.ordMap b) :=
  (j.transfer (.app 0 0 1) (fun _ => s) (push a (fun _ => b))).mp h

variable [OrdinalOrder O]

/-- No assumption that the critical point is the old first uncountable. -/
theorem fixes (a : O) (ha : a < M.omegaOne) : j.ordMap a = a := by
  obtain ⟨x, hx⟩ := (M.countable a).mpr ha
  have hc : N.codes (j.setMap x) (j.ordMap a) :=
    (j.transfer (.code 0 0) (fun _ => x) (fun _ => a)).mp hx
  have hb : N.bits (j.setMap x) = M.bits x := by
    funext m n
    exact propext (j.transfer (.bit 0 m n) (fun _ => x) (fun _ => a)).symm
  obtain ⟨p, hp, ep⟩ := M.sound x a hx
  obtain ⟨q, hq, eq⟩ := N.sound _ _ hc
  rw [hb] at hq
  exact eq.symm.trans ((positions_unique hq hp 0).trans ep)

/-- Transfer the entire predecessor condition, including new target reals. -/
theorem moves_omegaOne (s : M.Obj) : j.ordMap M.omegaOne = N.omegaOne := by
  let φ := Formula.allOrd (.implies (.lt 0 1) (.exSet (.code 0 0)))
  let ψ := Formula.allOrd (.implies (.exSet (.code 0 0)) (.lt 0 1))
  have f : ∀ a, a < j.ordMap M.omegaOne → ∃ x, N.codes x a :=
    (j.transfer φ (fun _ => s) (fun _ => M.omegaOne)).mp
      (fun a h => (M.countable a).mpr h)
  have g : ∀ a, (∃ x, N.codes x a) → a < j.ordMap M.omegaOne :=
    (j.transfer ψ (fun _ => s) (fun _ => M.omegaOne)).mp
      (fun a h => (M.countable a).mp h)
  exact byPred (fun t => (Iff.intro (f t) (g t)).trans (N.countable t))

end Elementary

/-- The graph has at least the segment through the old first uncountable.
The unbounded class that supplied it need not be an element of M. -/
structure Internal (M : World O) (s : O → O) where
  graph : M.Obj
  atCut : M.entry graph M.omegaOne (s M.omegaOne)
  below : ∀ a, a < M.omegaOne → M.entry graph a (s a)
  strict : ∀ a b c d, a < b → M.entry graph a c → M.entry graph b d → c < d

namespace Elementary

variable (j : Elementary M N) {s : O → O}

/-- The new ordinal at the old cut gets a value by first-order totality. -/
theorem fills (h : Internal M s) :
    ∀ a, a < j.ordMap M.omegaOne → ∃ b, N.entry (j.setMap h.graph) a b := by
  let φ := Formula.allOrd (.implies (.lt 0 1) (.exOrd (.app 0 1 0)))
  exact (j.transfer φ (fun _ => h.graph) (fun _ => M.omegaOne)).mp
    (fun a ha => ⟨s a, h.below a ha⟩)

/-- The comparison between two arbitrary target entries is transferred,
rather than only comparisons between entries in the pointwise image. -/
theorem strict_image (h : Internal M s) :
    ∀ a b c d, a < b → N.entry (j.setMap h.graph) a c →
      N.entry (j.setMap h.graph) b d → c < d := by
  let φ := Formula.allOrd (.allOrd (.allOrd (.allOrd
    (.implies (.lt 3 2) (.implies (.app 0 3 1) (.implies (.app 0 2 0) (.lt 1 0)))))))
  exact (j.transfer φ (fun _ => h.graph) (fun _ => M.omegaOne)).mp h.strict

end Elementary

end Sealing
