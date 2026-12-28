import Sealing.Model

/-! The source graph argument. No diagram or marker predicate occurs in
the elementary language used for these results. -/
namespace Sealing

universe u v w
variable {O : Type u} [LT O] [OrdinalOrder O]
variable {M : World.{u,v} O} {N : World.{u,w} O}
variable {s t : O → O}

/-- Pointwise action on a specified enumeration, allowing skipped indices. -/
def Tracks (j : Elementary M N) (s t r : O → O) : Prop :=
  ∀ a, j.ordMap (s a) = t (r a)

/-- Equality of the image class and the target class, with no reindexing assumed. -/
def MatchesOnto (j : Elementary M N) (s t : O → O) : Prop :=
  (∀ a, ∃ b, j.ordMap (s a) = t b) ∧ (∀ b, ∃ a, j.ordMap (s a) = t b)

namespace Elementary
variable (j : Elementary M N)

/-- An ordinal strictly separating all the earlier values from the value at the cut. -/
theorem gap (h : Internal M s) (collapse : M.omegaOne < N.omegaOne) :
    ∃ z, z < j.ordMap (s M.omegaOne) ∧
      ∀ a, a < M.omegaOne → j.ordMap (s a) < z := by
  have moved : M.omegaOne < j.ordMap M.omegaOne := by
    rw [j.moves_omegaOne h.graph]
    exact collapse
  obtain ⟨z, hz⟩ := j.fills h M.omegaOne moved
  refine ⟨z, j.strict_image h _ _ _ _ moved hz (j.app _ _ _ h.atCut), ?_⟩
  intro a ha
  have hval := j.app _ _ _ (h.below a ha)
  rw [j.fixes a ha] at hval
  exact j.strict_image h _ _ _ _ ha hval hz

theorem discontinuous (h : Internal M s) (collapse : M.omegaOne < N.omegaOne) :
    ¬ ContinuousAt (j.ordMap ∘ s) M.omegaOne := by
  obtain ⟨z, less, ub⟩ := j.gap h collapse
  intro hc
  obtain ⟨a, ha, hz⟩ := hc z less
  exact OrdinalOrder.irrefl z (OrdinalOrder.trans hz (ub a ha))

/-- Even a reindexing that skips indices cannot be continuous at the cut
when the target enumeration is continuous there at the image index. -/
theorem index_jump (h : Internal M s) (collapse : M.omegaOne < N.omegaOne)
    (it : Increasing t) {r : O → O} (track : Tracks j s t r)
    (ct : ContinuousAt t (r M.omegaOne)) : ¬ ContinuousAt r M.omegaOne := by
  intro cr
  apply j.discontinuous h collapse
  intro z hz
  change z < j.ordMap (s M.omegaOne) at hz
  rw [track] at hz
  obtain ⟨b, hb, zb⟩ := ct z hz
  obtain ⟨a, ha, ba⟩ := cr b hb
  refine ⟨a, ha, ?_⟩
  change z < j.ordMap (s a)
  rw [track]
  exact OrdinalOrder.trans zb (it ba)

/-- The target only needs continuity at nonzero limits. Continuity of the
index map would itself make the image index such a limit. -/
theorem club_index_jump (h : Internal M s) (collapse : M.omegaOne < N.omegaOne)
    (is : Increasing s) (it : Increasing t) {r : O → O} (track : Tracks j s t r)
    (pos : ∃ a, a < M.omegaOne)
    (closed : ∀ n, (∃ a, a < n) → ContinuousAt id n → ContinuousAt t n) :
    ¬ ContinuousAt r M.omegaOne := by
  have ir : Increasing r := by
    intro a b hab
    have lt := j.monotone h.graph (is hab)
    rw [track, track] at lt
    exact reflects it lt
  intro cr
  obtain ⟨a, ha⟩ := pos
  have lim : ContinuousAt id (r M.omegaOne) := by
    intro x hx
    obtain ⟨b, hb, xb⟩ := cr x hx
    exact ⟨r b, ir hb, xb⟩
  exact j.index_jump h collapse it track (closed _ ⟨r a, ir ha⟩ lim) cr

theorem no_matching (h : Internal M s) (collapse : M.omegaOne < N.omegaOne)
    (ct : ContinuousAt t M.omegaOne) :
    ¬ (∀ a, j.ordMap (s a) = t a) := by
  intro same
  apply j.discontinuous h collapse
  have eq : j.ordMap ∘ s = t := funext same
  rw [eq]
  exact ct

theorem no_bijection (h : Internal M s) (collapse : M.omegaOne < N.omegaOne)
    (is : Increasing s) (it : Increasing t) (ct : ContinuousAt t M.omegaOne) :
    ¬ MatchesOnto j s t := by
  rintro ⟨into, onto⟩
  let r := fun a => Classical.choose (into a)
  have tr : Tracks j s t r := fun a => Classical.choose_spec (into a)
  have ir : Increasing r := by
    intro a b hab
    have lt := j.monotone h.graph (is hab)
    rw [tr, tr] at lt
    exact reflects it lt
  have surj : ∀ b, ∃ a, r a = b := by
    intro b
    obtain ⟨a, eq⟩ := onto b
    have he : t (r a) = t b := (tr a).symm.trans eq
    refine ⟨a, ?_⟩
    rcases OrdinalOrder.tri (r a) b with lt | equal | gt
    · have impossible := it lt
      rw [he] at impossible
      exact False.elim (OrdinalOrder.irrefl _ impossible)
    · exact equal
    · have impossible := it gt
      rw [he] at impossible
      exact False.elim (OrdinalOrder.irrefl _ impossible)
  apply j.no_matching h collapse ct
  intro a
  exact (tr a).trans (congrArg t (increasing_onto_id ir surj a))

/-- Agreement before the cut suffices for strict separation at the cut. -/
theorem strict_at_cut (h : Internal M s) (collapse : M.omegaOne < N.omegaOne)
    (ct : ContinuousAt t M.omegaOne)
    (earlier : ∀ a, a < M.omegaOne → j.ordMap (s a) = t a) :
    t M.omegaOne < j.ordMap (s M.omegaOne) := by
  obtain ⟨z, lt, ub⟩ := j.gap h collapse
  rcases OrdinalOrder.tri (t M.omegaOne) z with hz | hz | hz
  · exact OrdinalOrder.trans hz lt
  · exact hz.symm ▸ lt
  · obtain ⟨a, ha, more⟩ := ct z hz
    rw [← earlier a ha] at more
    exact False.elim (OrdinalOrder.irrefl z (OrdinalOrder.trans more (ub a ha)))

end Elementary
end Sealing
