import Sealing.Order

/-! Increasing enumeration and ordinal ranks for an abstract well-order.
No use of choice of a global enumeration of the powerset. -/
namespace Sealing
universe u v
variable {O : Type u} [LT O] [OrdinalOrder O]

theorem find_minimal {X : Type v} {r : X → X → Prop} (wf : WellFounded r)
    (P : X → Prop) (ex : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, r y x → ¬ P y := by
  classical
  obtain ⟨x,hx⟩ := ex
  induction x using wf.induction with
  | h a ih =>
    by_cases p : ∃ y, r y a ∧ P y
    · obtain ⟨y,hy,h⟩ := p
      exact ih y hy h
    · exact ⟨a,hx,fun y hy h => p ⟨y,hy,h⟩⟩

theorem least_ord (P : O → Prop) (h : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, y < x → ¬ P y :=
  find_minimal OrdinalOrder.wf P h

theorem inc_inj {f : O → O} (h : Increasing f) : Function.Injective f := by
  intro a b he
  rcases OrdinalOrder.tri a b with hh | hh | hh
  · exact False.elim (OrdinalOrder.irrefl _ (he ▸ h hh))
  · exact hh
  · exact False.elim (OrdinalOrder.irrefl _ (he ▸ h hh))

/-- Enumerate by the least available element strictly above the
earlier values. An increasing supply guarantees that this never fails. -/
theorem enumerate_from {P : O → Prop} (h : O → O) (inc : Increasing h)
    (supply : ∀ x, P (h x)) :
    ∃ f : O → O, Increasing f ∧ ∀ b, (∃ a, f a = b) ↔ P b := by
  classical
  let ask := fun (a : O) (u : ∀ b, b < a → O) (t : O) =>
    P t ∧ ∀ b (e : b < a), u b e < t
  let next := fun a (u : ∀ b, b < a → O) =>
    if w : ∃ t, ask a u t then Classical.choose (least_ord _ w) else h a
  let f := OrdinalOrder.wf.fix (C := fun _ : O => O) next
  have spec (a : O) : P (f a) ∧ (∀ b, b < a → f b < f a) ∧
      (∀ t, t < f a → P t → ¬ ∀ b, b < a → f b < t) ∧ ¬ h a < f a := by
    induction a using (OrdinalOrder.wf (O := O)).induction with
    | h a ih =>
      have ok : ask a (fun b _ => f b) (h a) := by
        refine ⟨supply a,fun b hb => ?_⟩
        rcases OrdinalOrder.tri (f b) (h b) with z | z | z
        · exact OrdinalOrder.trans z (inc hb)
        · change f b < h a
          rw [z]; exact inc hb
        · exact False.elim ((ih b hb).2.2.2 z)
      have ex : ∃ t, ask a (fun b _ => f b) t := ⟨_,ok⟩
      have e : f a = Classical.choose (least_ord _ ex) := by
        change OrdinalOrder.wf.fix (C := fun _ : O => O) next a = _
        rw [WellFounded.fix_eq]
        exact dif_pos ex
      have z := Classical.choose_spec (least_ord _ ex)
      rw [← e] at z
      exact ⟨z.1.1,z.1.2,fun t ht pt ht' => z.2 t ht ⟨pt,ht'⟩,fun lt => z.2 _ lt ok⟩
  have strict : Increasing f := fun a b p => (spec b).2.1 a p
  have above : ∀ a, ¬ f a < a := by
    intro a
    induction a using (OrdinalOrder.wf (O := O)).induction with
    | h a ih => exact fun e => ih _ e (strict e)
  refine ⟨f,strict,fun b => ⟨?_,?_⟩⟩
  · rintro ⟨x,rfl⟩
    exact (spec x).1
  · intro pb
    obtain ⟨a,ha,lo⟩ := least_ord (fun i => ¬ f i < b) ⟨b,above b⟩
    rcases OrdinalOrder.tri (f a) b with l | e | l
    · exact False.elim (ha l)
    · exact ⟨a,e⟩
    · exact False.elim ((spec a).2.2.1 _ l pb (fun i hi =>
        Classical.byContradiction (lo i hi)))

/-- Recursively remove nodes all of whose successors are already
removed. If a node were left over, each stage would remove a fresh
node, contradicting the cardinal bound. -/
theorem ordinal_rank {X : Type v} {r : X → X → Prop} (wf : WellFounded r)
    (large : ∀ f : O → X, ¬ Function.Injective f) :
    ∃ rank : X → O, ∀ x y, r y x → rank y < rank x := by
  classical
  let step := fun (a : O) (f : ∀ b, b < a → X → Prop) (x : X) =>
    ∀ y, r y x → ∃ b e, f b e y
  let gone := OrdinalOrder.wf.fix (C := fun _ : O => X → Prop) step
  have recu (a : O) (x : X) : gone a x ↔ ∀ y, r y x → ∃ b, b < a ∧ gone b y := by
    change OrdinalOrder.wf.fix (C := fun _ : O => X → Prop) step a x ↔ _
    rw [WellFounded.fix_eq]
    simp only [step, exists_prop]
    rfl
  have all (x : X) : ∃ a, gone a x := by
    apply Classical.byContradiction
    intro h
    have fresh (a : O) : ∃ z, gone a z ∧ ∀ b, b < a → ¬ gone b z := by
      obtain ⟨z,hz,hy⟩ := find_minimal wf (fun z => ∀ b, b < a → ¬ gone b z)
        ⟨x,fun b _ hh => h ⟨b,hh⟩⟩
      refine ⟨z,(recu a z).mpr ?_,hz⟩
      intro y e
      exact Classical.byContradiction (fun bad => hy y e (fun b lt g => bad ⟨b,lt,g⟩))
    let v : O → X := fun a => Classical.choose (fresh a)
    have spec (a) : gone a (v a) ∧ ∀ b, b < a → ¬ gone b (v a) :=
      Classical.choose_spec (fresh a)
    apply large v
    intro a b he
    rcases OrdinalOrder.tri a b with l | e | l
    · exact False.elim ((spec b).2 a l (he ▸ (spec a).1))
    · exact e
    · exact False.elim ((spec a).2 b l (he.symm ▸ (spec b).1))
  let rank := fun x => Classical.choose (least_ord (fun a => gone a x) (all x))
  have hs (x) : gone (rank x) x ∧ ∀ b, b < rank x → ¬ gone b x :=
    Classical.choose_spec (least_ord _ (all x))
  refine ⟨rank,fun x y e => ?_⟩
  obtain ⟨b,hb,g⟩ := (recu _ _).mp (hs x).1 y e
  rcases OrdinalOrder.tri (rank y) b with l | eq | l
  · exact OrdinalOrder.trans l hb
  · rw [eq]; exact hb
  · exact False.elim ((hs y).2 b l g)

end Sealing
