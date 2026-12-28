import Sealing.Lists

/-! Projection of the club filter under a surjection. A sample is the union
of a sequence of finite lists. The lifting direction constructs a closed
sample whose projection is exactly the prescribed sample. -/
namespace Sealing.Positive.Approximation
universe u
variable {X Y : Type u}

def project (p : X → Y) (a : X → Prop) (y : Y) : Prop := ∃ x, a x ∧ p x = y

private theorem liftList (p : X → Y) {a : X → Prop} (v : List Y)
    (h : ∀ y ∈ v, project p a y) :
    ∃ w : List X, (∀ x ∈ w, a x) ∧ w.map p = v := by
  induction v with
  | nil => exact ⟨[], by simp⟩
  | cons y v ih =>
    obtain ⟨x,hx,e⟩ := h y (by simp)
    obtain ⟨w,hw,he⟩ := ih (fun z hz => h _ (by simp [hz]))
    exact ⟨x :: w, by simp [hx]; exact hw, by simp [he,e]⟩

theorem pull_club (p : X → Y) (r : Y → X) (hr : ∀ y, p (r y) = y)
    {t : (Y → Prop) → Prop} {bit : Prop} (h : ClubAnswer t bit) :
    ClubAnswer (fun a => t (project p a)) bit := by
  obtain ⟨f,hf⟩ := h
  refine ⟨fun i v => r (f i (v.map p)),fun s hs => ?_⟩
  let b : Sample Y := fun n => (s n).map p
  have eq : inside b = project p (inside s) := by
    funext y
    apply propext
    constructor
    · rintro ⟨n,hn⟩
      obtain ⟨x,hx,e⟩ := List.mem_map.mp hn
      exact ⟨x,⟨n,hx⟩,e⟩
    · rintro ⟨x,⟨n,hx⟩,e⟩
      exact ⟨n,List.mem_map.mpr ⟨x,hx,e⟩⟩
  change t (project p (inside s)) ↔ bit
  rw [← eq]
  apply hf
  intro i v hv
  rw [eq] at hv ⊢
  obtain ⟨w,hw,rfl⟩ := liftList p v hv
  exact ⟨_,hs i w hw,hr _⟩

/-- Grow a finite hull from a list of generators. -/
def hull (f : Rules X) (l : List X) : Nat → List X
  | 0 => l
  | n+1 => hull f l n ++ outputs f (hull f l n) n

private theorem hull_ext (f : Rules X) {l v : List X} (sub : ∀ x ∈ l, x ∈ v)
    {n m : Nat} (le : n ≤ m) : ∀ x ∈ hull f l n, x ∈ hull f v m := by
  induction le with
  | step _ ih =>
    intro x hx
    rw [hull]
    exact List.mem_append.mpr (.inl (ih _ hx))
  | refl =>
    induction n with
    | zero => exact sub
    | succ k ih =>
      intro x hx
      rw [hull] at hx ⊢
      rcases List.mem_append.mp hx with h | h
      · exact List.mem_append.mpr (.inl (ih _ h))
      apply List.mem_append.mpr
      right
      obtain ⟨i,hi,hi'⟩ := List.mem_flatMap.mp h
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hi'
      have sound (j : Nat) (a : List X) (ha : a ∈ tuples (hull f l k) j) :
          a.length ≤ j ∧ ∀ x ∈ a, x ∈ hull f l k := by
        induction j generalizing a with
        | zero => simp [tuples] at ha; simp [ha]
        | succ j ind =>
          rw [tuples, List.mem_cons] at ha
          rcases ha with rfl | ha
          · simp
          obtain ⟨b,hb,hb'⟩ := List.mem_flatMap.mp ha
          obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb'
          obtain ⟨hc₁,hc₂⟩ := ind c hc
          simp [hb,hc₁]
          exact hc₂
      obtain ⟨h₁,h₂⟩ := sound k w hw
      exact out_mem f _ (Nat.le_of_lt_succ (List.mem_range.mp hi)) h₁
        (fun x hx => ih x (h₂ x hx))

/-- Padding by one distinguished point ensures at least n inputs at
stage n, so one rule per output position suffices. -/
def prefixSample (s : Sample Y) (b : Y) : Sample Y
  | 0 => []
  | n+1 => b :: (prefixSample s b n ++ s n)

private theorem prefix_prop (s : Sample Y) {b} (hb : inside s b) (n) :
    n ≤ (prefixSample s b n).length ∧ ∀ y ∈ prefixSample s b n, inside s y := by
  induction n with
  | zero => simp [prefixSample]
  | succ n ih =>
    rw [prefixSample]
    refine ⟨by simp only [List.length_cons,List.length_append]; omega,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | h
    · exact hb
    rcases List.mem_append.mp h with h | h
    · exact ih.2 y h
    · exact ⟨n,h⟩

theorem push_club (p : X → Y) (r : Y → X) (hr : ∀ y, p (r y) = y)
    {t : (Y → Prop) → Prop} {bit : Prop}
    (h : ClubAnswer (fun a => t (project p a)) bit) : ClubAnswer t bit := by
  obtain ⟨f,hf⟩ := h
  let b := p (f 0 [])
  let g : Rules Y := fun i l => p (((hull f (l.map r) l.length)[i]?).getD (f 0 []))
  refine ⟨g,fun s hs => ?_⟩
  have hb : inside s b := by
    simpa [g,hull,b] using hs 0 [] (by simp)
  let l := prefixSample s b
  let a : Sample X := fun n => hull f ((l n).map r) n
  have ext {n m : Nat} (le : n ≤ m) : ∀ x ∈ a n, x ∈ a m := by
    apply hull_ext f _ le
    intro x hx
    obtain ⟨y,hy,e⟩ := List.mem_map.mp hx
    refine List.mem_map.mpr ⟨y,?_,e⟩
    induction le with
    | refl => exact hy
    | step _ ih => exact List.mem_cons.mpr (.inr (List.mem_append.mpr (.inl ih)))
  have boundedList (v : List X) (hv : ∀ x ∈ v, inside a x) : ∃ n, ∀ x ∈ v, x ∈ a n := by
    induction v with
    | nil => exact ⟨0,by simp⟩
    | cons x v ih =>
      obtain ⟨n,hn⟩ := hv x (by simp)
      obtain ⟨m,hm⟩ := ih (fun y hy => hv y (by simp [hy]))
      refine ⟨n+m,fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | h'
      · exact ext (by omega : n ≤ n+m) _ hn
      · exact ext (by omega : m ≤ n+m) _ (hm y h')
  have closed : Closed a f := by
    intro i v hv
    obtain ⟨m,hm⟩ := boundedList v hv
    let n := m + i + v.length
    refine ⟨n+1,?_⟩
    change f i v ∈ hull f ((l (n+1)).map r) (n+1)
    rw [hull]
    have sub : ∀ x ∈ (l n).map r, x ∈ (l (n+1)).map r := by
      intro x hx
      obtain ⟨y,hy,e⟩ := List.mem_map.mp hx
      exact List.mem_map.mpr ⟨y,List.mem_cons.mpr (.inr (List.mem_append.mpr (.inl hy))),e⟩
    exact List.mem_append.mpr (.inr (out_mem f _ (by unfold n; omega : i ≤ n)
      (by unfold n; omega : v.length ≤ n) (fun x hx =>
        hull_ext f sub (Nat.le_refl n) x (ext (by unfold n; omega) x (hm x hx)))))
  have eq : project p (inside a) = inside s := by
    funext y
    apply propext
    constructor
    · rintro ⟨x,⟨n,hx⟩,rfl⟩
      obtain ⟨hlen,hsub⟩ := prefix_prop s hb n
      have mem := hull_ext f (l := (l n).map r) (fun _ e => e) hlen x hx
      obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp mem
      have z := hs i (l n) hsub
      change inside s (p (((hull f ((l n).map r) (l n).length)[i]?).getD (f 0 []))) at z
      change (hull f ((l n).map r) (l n).length)[i]? = some x at hi
      simpa [hi] using z
    · rintro ⟨n,hn⟩
      refine ⟨r y,⟨n+1,?_⟩,hr _⟩
      have hi : r y ∈ (l (n+1)).map r :=
        List.mem_map.mpr ⟨y,List.mem_cons.mpr (.inr (List.mem_append.mpr (.inr hn))),rfl⟩
      exact hull_ext f (l := (l (n+1)).map r) (fun _ e => e) (Nat.zero_le (n+1)) _ hi
  change t (inside s) ↔ bit
  rw [← eq]
  exact hf a closed

theorem projection {p : X → Y} (hp : Function.Surjective p)
    (t : (Y → Prop) → Prop) (bit : Prop) :
    ClubAnswer (fun a => t (project p a)) bit ↔ ClubAnswer t bit := by
  let r := fun y => Classical.choose (hp y)
  have hr : ∀ y, p (r y) = y := fun y => Classical.choose_spec (hp y)
  exact ⟨push_club p r hr, pull_club p r hr⟩

end Sealing.Positive.Approximation
