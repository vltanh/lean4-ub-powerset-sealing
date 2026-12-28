import Sealing.Range
import Sealing.Order

/-! Finite presentations and simultaneous comparison in a companion.
The occurrence lists carry actual ordinals for eval, indices for denote.
Formula and term numbers stand for a fixed common numbering. -/
namespace Sealing.Positive
universe u
variable {O F B F' B' F'' B'' : Type u} {G H : Ground.{u}}

structure Term (F B O : Type u) where
  tag : Nat
  fs : List F
  bs : List B
  os : List O

abbrev Code (G : Ground.{u}) (O : Type u) := Term (Family G) (UB G) O

def Term.sub (f : F → F') (b : B → B') (s : O → O) (t : Term F B O) : Term F' B' O :=
  ⟨t.tag, t.fs.map f, t.bs.map b, t.os.map s⟩

theorem Term.compose (f : F → F') (b : B → B') (s : O → O)
    (g : F' → F'') (d : B' → B'') (r : O → O) :
    Term.sub g d r ∘ Term.sub f b s = Term.sub (g ∘ f) (d ∘ b) (r ∘ s) := by
  funext t
  simp only [sub, Function.comp_apply, List.map_map]

@[simp] theorem Term.identity (t : Term F B O) : Term.sub id id id t = t := by
  simp [sub]

variable [LT O]
/-- Tests 0..3 express equality, ordinalhood, the ordinary domain
and the position relation. Tests 4+3*n express the sharp scheme,
5+3*n relativize to D, and 6+3*n allow arbitrary formulas on K. -/
structure Model (O : Type u) [LT O] (G : Ground.{u}) where
  K : Type u
  gamma : K
  family : Family G → K
  point : UB G → K
  ord : O → K
  k : O → O
  i : O → O
  sharp : K
  ordinary : K → Prop
  holds : Nat → List K → Prop
  holdsD : Nat → List K → Prop
  eval : Code G O → K
  eqtest : ∀ a b, holds 0 [a,b] ↔ a = b
  ordinal : ∀ a, holds 1 [a] ↔ ∃ z, a = ord z
  domain : ∀ a, holds 2 [gamma,a] ↔ ordinary a
  inD : ∀ b, ordinary (point b)
  relativize : ∀ n xs, (∀ x ∈ xs, ordinary x) →
    (holds (5+3*n) (gamma :: xs) ↔ holdsD n xs)
  scheme : ∀ n, holds (4+3*n) [gamma,sharp]
  uniqueSharp : ∀ q, (∀ n, holds (4+3*n) [gamma,q]) → q = sharp
  position : ∀ a b, holds 3 [gamma,sharp,ord a,ord b] ↔ i a = b
  gammaTerm : eval ⟨0,[],[],[]⟩ = gamma
  famTerm : ∀ y, eval ⟨1,[y],[],[]⟩ = family y
  pointTerm : ∀ b, eval ⟨2,[],[b],[]⟩ = point b
  ordTerm : ∀ a, eval ⟨3,[],[],[a]⟩ = ord a
  generate : ∀ a, ∃ t, eval (Term.sub id id k t) = a
  indisc : ∀ r, Increasing r → ∀ n (ts : List (Code G O)),
    holds n (ts.map (eval ∘ Term.sub id id k)) ↔
    holds n (ts.map (eval ∘ Term.sub id id (k ∘ r)))

def Model.denote (A : Model O G) := A.eval ∘ Term.sub id id A.k

/-- Each choice of comparison supplies one tower on the right and
descent data for each source family. These are not maps on K. -/
structure Pair (G H : Ground.{u}) where
  M : Ground.{u}
  j : Tower H M
  descent : Family G → Descent H M
  same : ∀ y, (descent y).j = j
  point : UB G → UB H

def Pair.image (p : Pair G H) (y : Family G) : Family H := (p.descent y).value

theorem Pair.align (p : Pair G H) (y : Family G) :
    p.j.family (p.image y).val = (p.descent y).star.val := by
  have h := (p.descent y).range_identity
  rw [p.same] at h
  exact h

def Pair.sub (p : Pair G H) : Code G O → Code H O := Term.sub p.image p.point id

/-- Two separate truth calculations, on actual ordinal arguments,
in a common collapse. The first uses the star values, the second
the tower images of arbitrary target families. -/
structure Span (A : Model O G) (B : Model O H) (p : Pair G H) where
  common : Nat → List (Term p.M.Fam p.M.Point O) → Prop
  left : O → O
  right : O → O
  high : O → O
  inc : Increasing high
  markA : ∀ a, A.k (high a) = high a
  markB : ∀ a, B.k (high a) = high a
  fixedA : ∀ a, left (high a) = high a
  fixedB : ∀ a, right (high a) = high a
  source : ∀ n (ts : List (Code G O)), A.holds n (ts.map A.eval) ↔
    common n (ts.map (Term.sub (fun y => (p.descent y).star.val)
      (fun b => p.j.point (p.point b).val) left))
  target : ∀ n (ts : List (Code H O)), B.holds n (ts.map B.eval) ↔
    common n (ts.map (Term.sub (fun y => p.j.family y.val)
      (fun b => p.j.point b.val) right))

variable {A : Model O G} {D : Model O H} {p : Pair G H}
namespace Span
variable (s : Span A D p)
include s

theorem diagram (n : Nat) (ts : List (Code G O)) :
    A.holds n (ts.map A.denote) ↔ D.holds n ((ts.map p.sub).map D.denote) := by
  have ma : A.k ∘ s.high = s.high := funext s.markA
  have mb : D.k ∘ s.high = s.high := funext s.markB
  have ha : s.left ∘ s.high = s.high := funext s.fixedA
  have hb : s.right ∘ s.high = s.high := funext s.fixedB
  unfold Model.denote
  rw [A.indisc s.high s.inc, D.indisc s.high s.inc, ma, mb,
    ← List.map_map, ← List.map_map, s.source, s.target]
  have hf : (fun y : Family H => p.j.family y.val) ∘ p.image =
      (fun y => (p.descent y).star.val) := funext p.align
  simp only [Pair.sub, List.map_map, Term.compose, Function.comp_id, Function.id_comp,
    ha, hb, hf]
  <;> rfl

theorem congr (t u : Code G O) :
    A.denote t = A.denote u ↔ D.denote (p.sub t) = D.denote (p.sub u) := by
  rw [← A.eqtest, ← D.eqtest]
  exact s.diagram 0 [t,u]
end Span

noncomputable def Model.rep (A : Model O G) (x : A.K) : Code G O :=
  Classical.choose (A.generate x)

theorem Model.rep_eq (A : Model O G) (x : A.K) : A.denote (A.rep x) = x :=
  Classical.choose_spec (A.generate x)

noncomputable def lift (A : Model O G) (D : Model O H) (p : Pair G H) (x : A.K) :=
  D.denote (p.sub (A.rep x))

namespace Span
variable (s : Span A D p)
include s

theorem onTerm (t : Code G O) :
    lift A D p (A.denote t) = D.denote (p.sub t) :=
  (s.congr _ t).mp (A.rep_eq _)

theorem elementary (n : Nat) (xs : List A.K) :
    A.holds n xs ↔ D.holds n (xs.map (lift A D p)) := by
  have h := s.diagram n (xs.map A.rep)
  have eq : A.denote ∘ A.rep = id := funext A.rep_eq
  rw [List.map_map, eq, List.map_id, List.map_map, List.map_map] at h
  exact h

theorem injective : Function.Injective (lift A D p) := by
  intro x y e
  exact (A.eqtest x y).mp ((s.elementary 0 [x,y]).mpr ((D.eqtest _ _).mpr e))

theorem gamma : lift A D p A.gamma = D.gamma := by
  have h := s.onTerm ⟨0,[],[],[]⟩
  simpa [Model.denote, Pair.sub, Term.sub, A.gammaTerm, D.gammaTerm] using h

theorem families (y : Family G) : lift A D p (A.family y) = D.family (p.image y) := by
  have h := s.onTerm ⟨1,[y],[],[]⟩
  simpa [Model.denote, Pair.sub, Term.sub, A.famTerm, D.famTerm] using h

theorem points (b : UB G) : lift A D p (A.point b) = D.point (p.point b) := by
  have h := s.onTerm ⟨2,[],[b],[]⟩
  simpa [Model.denote, Pair.sub, Term.sub, A.pointTerm, D.pointTerm] using h

theorem markers (a : O) : lift A D p (A.ord (A.k a)) = D.ord (D.k a) := by
  have h := s.onTerm ⟨3,[],[],[a]⟩
  simpa [Model.denote, Pair.sub, Term.sub, A.ordTerm, D.ordTerm] using h

theorem sharp : lift A D p A.sharp = D.sharp := by
  apply D.uniqueSharp
  intro n
  have h := (s.elementary _ _).mp (A.scheme n)
  simpa only [List.map_cons, List.map_nil, s.gamma] using h

theorem ordinals (a : O) : ∃ b, lift A D p (A.ord a) = D.ord b :=
  (D.ordinal _).mp ((s.elementary 1 [A.ord a]).mp ((A.ordinal _).mpr ⟨a,rfl⟩))

theorem index (a b : O) (e : lift A D p (A.ord a) = D.ord b) :
    lift A D p (A.ord (A.i a)) = D.ord (D.i b) := by
  obtain ⟨c,hc⟩ := s.ordinals (A.i a)
  have h := (s.elementary _ _).mp ((A.position a (A.i a)).mpr rfl)
  simp only [List.map_cons, List.map_nil, s.gamma, s.sharp, e, hc] at h
  rw [hc, (D.position b c).mp h]

theorem domain (x) : A.ordinary x ↔ D.ordinary (lift A D p x) := by
  rw [← A.domain, ← D.domain, s.elementary]
  simp only [List.map_cons, List.map_nil, s.gamma]

theorem restriction (n) (xs : List A.K) (h : ∀ x ∈ xs, A.ordinary x) :
    A.holdsD n xs ↔ D.holdsD n (xs.map (lift A D p)) := by
  have hw : ∀ z ∈ xs.map (lift A D p), D.ordinary z := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    exact (s.domain x).mp (h x hx)
  rw [← A.relativize n xs h, ← D.relativize n _ hw, s.elementary]
  simp only [List.map_cons, s.gamma]

end Span
end Sealing.Positive
