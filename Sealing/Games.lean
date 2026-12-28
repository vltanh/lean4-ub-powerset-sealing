import Std

/-! Coded AD+ transfer (O.6). Work over the common reals. An ordinal
move set is presented by a prewellordering of the reals. Graphs of
continuous payoff maps and strategies are coded as sets of reals.
Borel witnesses, in contrast, need not be sets of reals. -/
namespace Sealing.Positive
universe u
variable {R M P : Type u}

def pullGraph (q : R → M) (f : (Nat → M) → R) (u : Nat → R) (x : R) :
    Prop := f (q ∘ u) = x

theorem lift_play {q : R → M} (onto : Function.Surjective q) (x : Nat → M) :
    ∃ u, q ∘ u = x :=
  ⟨fun n => Classical.choose (onto (x n)),funext (fun n => Classical.choose_spec (onto (x n)))⟩

/-- Recovery uses a code for the whole graph, not a chosen section in D. -/
theorem recover_graph {q : R → M} (onto : Function.Surjective q)
    (f : (Nat → M) → R) (x : Nat → M) (y : R) :
    f x = y ↔ ∃ u, q ∘ u = x ∧ pullGraph q f u y := by
  constructor
  · obtain ⟨u,rfl⟩ := lift_play onto x
    exact fun h => ⟨u,rfl,h⟩
  · rintro ⟨u,rfl,h⟩
    exact h

/-- The non-strict relation on reals is a code for the move
ordinal. Its quotient has the same order type on either side. -/
structure GameCodes (P : Type u) where
  Real : Type u
  Borel : Type u
  serial : P → Prop
  chain : P → (Nat → Real) → Prop
  represents : Borel → P → Prop
  prewellorder : P → Prop
  Moves : P → Type u
  quotient : ∀ p, Real → Moves p
  onto : ∀ p, prewellorder p → Function.Surjective (quotient p)
  continuousGraph : P → P → Prop
  map : ∀ p, P → (Nat → Moves p) → Real
  member : P → Real → Prop
  strategy : P → P → Bool → Prop
  follows : ∀ p, P → Bool → (Nat → Moves p) → Prop

def GameCodes.wins (c : GameCodes P) (p g a s : P) (player : Bool) : Prop :=
  c.strategy p s player ∧ ∀ x, c.follows p s player x →
    (player = true ↔ c.member a (c.map p g x))

def GameCodes.onReals (c : GameCodes P) (p g a s : P) (player : Bool) : Prop :=
  c.strategy p s player ∧ ∀ u, c.follows p s player (c.quotient p ∘ u) →
    (player = true ↔ c.member a (c.map p g (c.quotient p ∘ u)))

theorem GameCodes.criterion (c : GameCodes P) {p : P} (hp : c.prewellorder p)
    (g a s : P) (player : Bool) :
    c.wins p g a s player ↔ c.onReals p g a s player := by
  constructor
  · exact fun ⟨h,w⟩ => ⟨h,fun _ => w _⟩
  · rintro ⟨h,w⟩
    refine ⟨h, fun x => ?_⟩
    obtain ⟨u,rfl⟩ := lift_play (c.onto p hp) x
    exact w u

/-- Codes are tested in a given real pointclass and a domain of
ordinal-set codes. All validity tests use the common real universe. -/
structure GameCodes.ADplus (c : GameCodes P) (has : P → Prop) (ordCode : c.Borel → Prop) :
    Prop where
  dc : ∀ a, has a → c.serial a → ∃ seq, c.chain a seq
  borel : ∀ a, has a → ∃ b, ordCode b ∧ c.represents b a
  determined : ∀ p g a, has p → c.prewellorder p → has g → c.continuousGraph p g →
    has a → ∃ s player, has s ∧ c.wins p g a s player

theorem GameCodes.transfer {c : GameCodes P} {D K : P → Prop} {d k : c.Borel → Prop}
    (hd : c.ADplus D d) (eq : ∀ a, D a ↔ K a) (up : ∀ b, d b → k b) :
    c.ADplus K k := by
  constructor
  · exact fun a ha => hd.dc a ((eq _).mpr ha)
  · intro a ha
    obtain ⟨b,hb,h⟩ := hd.borel a ((eq _).mpr ha)
    exact ⟨b, up _ hb,h⟩
  · intro p g a hp pw hg hc ha
    obtain ⟨s,t,hs,win⟩ := hd.determined p g a ((eq _).mpr hp) pw
      ((eq _).mpr hg) hc ((eq _).mpr ha)
    exact ⟨s,t,(eq _).mp hs,win⟩

end Sealing.Positive
