import Sealing.Club
import Sealing.Gap

/-!
Exact disagreement for generating markers. For this application 'entry'
also permits a disjoint tag for a diagram code. Its interpretation on that
tag is the definable ordinal-position relation, not a set-sized graph for
the entire class. The direct obstruction in Gap uses only ordinary graphs.
-/
namespace Sealing

universe u v w p
variable {O : Type u} [LT O] [OrdinalOrder O]
variable {M : World.{u,v} O} {N : World.{u,w} O}
variable {s t : O → O} {j : Elementary M N}

/-- Inputs to the exact calculation. The two target diagrams may initially
differ. Both must realize the same semantics on full target base tuples.
This is the set-theoretic transfer of the indiscernibility scheme. -/
structure DiagramData (j : Elementary M N) (s t : O → O) where
  tag : M.Obj
  source : ∀ a, M.entry tag a (s a)
  presentation : Presentation.{u,p} O
  carried : presentation.Test → Prop
  actual : presentation.Test → Prop
  carriedClub : Realized presentation.truth carried
  actualClub : Realized presentation.truth actual
  read : ∀ a b, N.entry (j.setMap tag) a b → presentation.AtPosition carried a b
  target : ∀ a, presentation.AtPosition actual a (t a)

variable [CountableSup O]

theorem index_transport (D : DiagramData j s t) : Tracks j s t j.ordMap := by
  intro a
  exact D.presentation.agree D.carriedClub D.actualClub
    (D.read _ _ (j.app _ _ _ (D.source a))) (D.target _)

/-- No onto hypothesis is used for the exact image or for skipped indices. -/
theorem exact_image (D : DiagramData j s t) :
    (∀ a, a < M.omegaOne → j.ordMap (s a) = t a) ∧
    j.ordMap (s M.omegaOne) = t N.omegaOne := by
  have tr := index_transport D
  exact ⟨fun a ha => (tr a).trans (congrArg t (j.fixes a ha)),
    (tr _).trans (congrArg t (j.moves_omegaOne D.tag))⟩

theorem omitted_interval (D : DiagramData j s t) (inc : Increasing t)
    (b : O) (lo : ¬ b < M.omegaOne) (hi : b < N.omegaOne) :
    ¬ ∃ a, j.ordMap (s a) = t b := by
  rintro ⟨a, eq⟩
  rcases OrdinalOrder.tri a M.omegaOne with less | same | more
  · have hit := (exact_image D).1 a less
    rw [eq] at hit
    rcases OrdinalOrder.tri a b with ab | ab | ab
    · have bad := inc ab
      rw [hit] at bad
      exact OrdinalOrder.irrefl _ bad
    · exact lo (ab ▸ less)
    · exact lo (OrdinalOrder.trans ab less)
  · subst a
    have hit := (exact_image D).2
    rw [eq] at hit
    have bad := inc hi
    rw [hit] at bad
    exact OrdinalOrder.irrefl _ bad
  · have lt := j.monotone D.tag more
    rw [j.moves_omegaOne D.tag] at lt
    have bad := inc (OrdinalOrder.trans hi lt)
    rw [← index_transport D a, eq] at bad
    exact OrdinalOrder.irrefl _ bad

/-- An argument index in the finite tail at a is obtained by finitely
many successor steps from a. The other arguments are below a. -/
inductive Near (next : O → O) (a : O) : O → Prop where
  | lower {x} : x < a → Near next a x
  | here : Near next a a
  | step {x} : Near next a x → Near next a (next x)

omit [CountableSup O] in
theorem near_below {next : O → O} {a n x : O} (ha : a < n)
    (limit : ∀ y, y < n → next y < n) (hx : Near next a x) : x < n := by
  induction hx with
  | lower h => exact OrdinalOrder.trans h ha
  | here => exact ha
  | step _ ih => exact limit _ ih

/-- The finite term data include base parameters. The interpretation
of each transported term uses the same target base for both maps. -/
structure TermData (s t f g : O → O) where
  next : O → O
  Term : Type p
  src : Term → List O → O
  dst : Term → List O → O
  bounded : ∀ a x, x < s a → ∃ e l, src e l = x ∧ ∀ i ∈ l, Near next a i
  liftTerm : ∀ e l, f (src e l) = dst e (l.map f)
  matchTerm : ∀ e l, g (src e l) = dst e l
  matchMarker : ∀ a, g (s a) = t a

omit [CountableSup O] [OrdinalOrder O] in
theorem map_fixed {f : O → O} {n : O}
    (fix : ∀ a, a < n → f a = a) (l : List O) (bound : ∀ a ∈ l, a < n) :
    l.map f = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, fix x (bound x (by simp)), ih (fun a ha => bound a (by simp [ha]))]

theorem first_disagreement {g : O → O} (D : DiagramData j s t)
    (terms : TermData s t j.ordMap g)
    (limit : ∀ a, a < M.omegaOne → terms.next a < M.omegaOne)
    (cs : ContinuousAt s M.omegaOne) (it : Increasing t)
    (collapse : M.omegaOne < N.omegaOne) :
    (∀ x, x < s M.omegaOne → j.ordMap x = g x) ∧
    g (s M.omegaOne) = t M.omegaOne ∧
    t M.omegaOne < t N.omegaOne ∧ t N.omegaOne = j.ordMap (s M.omegaOne) := by
  refine ⟨?_, terms.matchMarker _, it collapse, (exact_image D).2.symm⟩
  intro x hx
  obtain ⟨a, ha, xa⟩ := cs x hx
  obtain ⟨e, l, rfl, hl⟩ := terms.bounded a x xa
  have bound : ∀ i ∈ l, i < M.omegaOne := fun i hi =>
    near_below ha limit (hl i hi)
  rw [terms.liftTerm, terms.matchTerm, map_fixed j.fixes l bound]

end Sealing
