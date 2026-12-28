import Std

/-! O.5. We work in the common extension, where all the countable
subsets of each support are shared. Two club witnesses may be new
to one another. We construct a countable simultaneous closure. -/
namespace Sealing.Positive.Approximation

universe u
variable {X : Type u}
abbrev Rules (X : Type u) := Nat → List X → X
abbrev Sample (X : Type u) := Nat → List X
def inside (s : Sample X) (x : X) : Prop := ∃ n, x ∈ s n
def Closed (s : Sample X) (f : Rules X) :=
  ∀ i l, (∀ x ∈ l, inside s x) → inside s (f i l)

/-- Enumerate all argument lists of length at most n over a finite list. -/
def tuples (l : List X) : Nat → List (List X)
  | 0 => [[]]
  | n+1 => [] :: l.flatMap (fun x => (tuples l n).map (x :: ·))

theorem tuples_mem (l v : List X) (n) (h : ∀ x ∈ v, x ∈ l) (k : v.length ≤ n) :
    v ∈ tuples l n := by
  induction n generalizing v with
  | zero =>
    cases v with
    | nil => simp [tuples]
    | cons _ _ => simp at k
  | succ n ih =>
    cases v with
    | nil => simp [tuples]
    | cons a t =>
      refine List.mem_cons.mpr (Or.inr (List.mem_flatMap.mpr ⟨a,h a (by simp),?_⟩))
      apply List.mem_map.mpr
      exact ⟨t,ih t (fun x hx => h _ (by simp [hx])) (by simpa using k),rfl⟩

def outputs (f : Rules X) (l : List X) (n : Nat) : List X :=
  (List.range (n+1)).flatMap (fun i => (tuples l n).map (f i))

theorem out_mem (f : Rules X) (l : List X) {n i} {v : List X}
    (hi : i ≤ n) (hv : v.length ≤ n) (h : ∀ x ∈ v, x ∈ l) :
    f i v ∈ outputs f l n :=
  List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (by omega),
    List.mem_map.mpr ⟨v,tuples_mem _ _ _ h hv,rfl⟩⟩

def closeBoth (f g : Rules X) : Sample X
  | 0 => []
  | n+1 =>
    let l := closeBoth f g n
    l ++ (outputs f l n ++ outputs g l n)

theorem upward (f g : Rules X) {x : X} {n m : Nat} (h : x ∈ closeBoth f g n)
    (le : n ≤ m) : x ∈ closeBoth f g m := by
  induction le with
  | refl => exact h
  | step _ ih => rw [closeBoth]; exact List.mem_append.mpr (.inl ih)

theorem bounded (f g : Rules X) (v : List X) (h : ∀ x ∈ v, inside (closeBoth f g) x) :
    ∃ n, ∀ x ∈ v, x ∈ closeBoth f g n := by
  induction v with
  | nil => exact ⟨0, by simp⟩
  | cons a v ih =>
    obtain ⟨m,hm⟩ := h a (by simp)
    obtain ⟨n,hn⟩ := ih (fun x hx => h _ (by simp [hx]))
    refine ⟨m+n,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with e | e
    · exact e.symm ▸ upward f g hm (by omega : m ≤ m+n)
    · exact upward f g (hn x e) (by omega)

theorem simultaneous (f g : Rules X) :
    Closed (closeBoth f g) f ∧ Closed (closeBoth f g) g := by
  have h : ∀ i v, (∀ x ∈ v, inside (closeBoth f g) x) →
      inside (closeBoth f g) (f i v) ∧ inside (closeBoth f g) (g i v) := by
    intro i v hv
    obtain ⟨k,hk⟩ := bounded f g v hv
    let n := k + i + v.length
    have hs : ∀ x ∈ v, x ∈ closeBoth f g n :=
      fun x hx => upward _ _ (hk x hx) (by unfold n; omega)
    have mem := fun a => out_mem a _ (by unfold n; omega : i ≤ n)
      (by unfold n; omega : v.length ≤ n) hs
    constructor
    · refine ⟨n+1,?_⟩
      rw [closeBoth]
      exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inl (mem f))))
    · refine ⟨n+1,?_⟩
      rw [closeBoth]
      exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inr (mem g))))
  exact ⟨fun i v hv => (h i v hv).1,fun i v hv => (h i v hv).2⟩

def ClubAnswer (test : (X → Prop) → Prop) (bit : Prop) : Prop :=
  ∃ f : Rules X, ∀ s : Sample X, Closed s f → (test (inside s) ↔ bit)

/-- An exception on a stationary set would be seen by a generic seed.
This is the only use of the seed rule here. -/
theorem by_seed {test : (X → Prop) → Prop} {bit : Prop}
    {Generic : Type u} (atSeed : Generic → Prop)
    (stationary : (∀ f : Rules X, ∃ s : Sample X, Closed s f ∧ ¬ (test (inside s) ↔ bit)) →
      ∃ j, ¬ (atSeed j ↔ bit))
    (compute : ∀ j, atSeed j ↔ bit) : ClubAnswer test bit := by
  apply Classical.byContradiction
  intro h
  have bad : ∀ f : Rules X, ∃ s : Sample X, Closed s f ∧ ¬ (test (inside s) ↔ bit) := by
    intro f
    apply Classical.byContradiction
    intro hn
    apply h
    refine ⟨f,fun s hs => ?_⟩
    exact Classical.byContradiction (fun e => hn ⟨s,hs,e⟩)
  obtain ⟨j,e⟩ := stationary bad
  exact e (compute j)

theorem unique {test : (X → Prop) → Prop} {a b : Prop}
    (ha : ClubAnswer test a) (hb : ClubAnswer test b) : a ↔ b := by
  obtain ⟨f,hf⟩ := ha
  obtain ⟨g,hg⟩ := hb
  obtain ⟨u,v⟩ := simultaneous f g
  exact (hf _ u).symm.trans (hg _ v)

/- None denotes a missing entry. Some (fun _ => False) is a defined
empty family. The domain bit is essential for telling them apart. -/
variable {P I : Type u}
def bit (v : Option (P → Prop)) (b : Option P) : Prop :=
  match v,b with
  | none,_ => False
  | some _,none => True
  | some f,some x => f x

theorem ordered_lists {a b : I → Option (P → Prop)}
    {S : I → Type u} (test : ∀ i, Option P → (S i → Prop) → Prop)
    (left : ∀ i p, ClubAnswer (test i p) (bit (a i) p))
    (right : ∀ i p, ClubAnswer (test i p) (bit (b i) p)) :
    a = b := by
  funext i
  have h : ∀ p, bit (a i) p ↔ bit (b i) p :=
    fun p => unique (left i p) (right i p)
  revert h
  generalize a i = v
  generalize b i = w
  cases v <;> cases w <;> intro h
  · rfl
  all_goals first
    | exact False.elim ((h none).mpr True.intro)
    | exact False.elim ((h none).mp True.intro)
    | exact congrArg some (funext fun p => propext (h (some p)))

end Sealing.Positive.Approximation
