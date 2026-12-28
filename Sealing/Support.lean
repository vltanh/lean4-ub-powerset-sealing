import Sealing.Question
import Sealing.Enumeration

/-!
Finite supports in the uncollapse calculation of Lemma O.7.
The elementary comparisons below concern tests on actual ordinal
arguments. Neither the enumeration nor its effect on values is supplied.
-/
namespace Sealing.Positive
universe u
variable {O : Type u} [LT O] {G H : Ground.{u}}
variable {A : Model O G} {B : Model O H} {J L : O → O}

namespace Support
abbrev Graph (O : Type u) := List O → O → Prop

/-- The nonordinal parameters and term number stay fixed. -/
def graph (A : Model O G) (t : Code G O) : Graph O :=
  fun p b => A.denote {t with os := p} = A.ord b

def Tail (F : Graph O) (p : List O) (n : Nat) (b : O) : Prop :=
  ∃ l : List O, l.length = n ∧ F (p ++ l) b

def Below (F : Graph O) (p : List O) (n : Nat) (b z : O) : Prop :=
  ∃ x, x < z ∧ Tail F (p ++ [x]) n b

omit [LT O] in
theorem head {F : Graph O} {p : List O} {n : Nat} {b : O} :
    Tail F p (n+1) b ↔ ∃ x, Tail F (p ++ [x]) n b := by
  constructor
  · rintro ⟨l,hl,h⟩
    cases l with
    | nil => cases hl
    | cons x xs =>
      exact ⟨x,xs,Nat.succ.inj hl,by simpa using h⟩
  · rintro ⟨x,l,hl,h⟩
    exact ⟨x::l,by simp [hl],by simpa using h⟩

/-- Three existential tests for the comparison to the common collapse.
The zero-length tail is the graph test itself. -/
structure Transfer (F U : Graph O) (j : O → O) : Prop where
  domain : ∀ p, (∃ b, F p b) ↔ ∃ b, U (p.map j) b
  tail : ∀ p n b, Tail F p n b ↔ Tail U (p.map j) n (j b)
  below : ∀ p n b z, Below F p n b z ↔ Below U (p.map j) n (j b) (j z)

theorem Transfer.value {F U : Graph O} (T : Transfer F U J) (p b) :
    F p b ↔ U (p.map J) (J b) := by
  simpa [Tail] using T.tail p 0 b

omit [LT O] in
theorem preimage (p : List O) (h : ∀ x ∈ p, ∃ y, J x = L y) :
    ∃ q, List.map L q = p.map J := by
  induction p with
  | nil => exact ⟨[],rfl⟩
  | cons a l ih =>
    obtain ⟨b,hb⟩ := h a (by simp)
    obtain ⟨q,hq⟩ := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    exact ⟨b::q,by simp [hb,hq]⟩

end Support
open Support

/-- Each future comparison has a common functional interpretation
of each test. The supply is provided by common fixed cardinals. -/
structure Vertex (A : Model O G) (J : O → O) where
  future : (O → O) → Prop
  strict : Increasing J
  supply : ∃ h : O → O, Increasing h ∧ ∀ i f, future f → J (h i) = f (h i)
  test : ∀ f, future f → ∀ t : Code G O, ∃ U F : Graph O,
    (∀ p x y, U p x → U p y → x = y) ∧ Transfer (graph A t) U J ∧ Transfer F U f

namespace Vertex
variable (v : Vertex A J)

def safe (b : O) := ∀ f, v.future f → ∃ y, J b = f y

theorem closed (t : Code G O) (p : List O) (b : O) (hp : ∀ x ∈ p, v.safe x)
    (h : graph A t p b) : v.safe b := by
  intro f hf
  obtain ⟨U,F,uniq,s,r⟩ := v.test f hf t
  obtain ⟨q,hq⟩ := preimage p (fun x hx => hp x hx f hf)
  have u := (s.value p b).mp h
  rw [← hq] at u
  obtain ⟨y,hy⟩ := (r.domain q).mpr ⟨_,u⟩
  exact ⟨y,uniq _ _ _ u ((r.value q y).mp hy)⟩

variable [OrdinalOrder O]

/-- The least possible next argument has the same image on both
sides because each side reflects the bounded existential test. -/
theorem supported (t : Code G O) {b : O} (hb : v.safe b)
    (n : Nat) (p : List O) (hp : ∀ x ∈ p, v.safe x) (h : Tail (graph A t) p n b) :
    ∃ l, (∀ x ∈ l, v.safe x) ∧ graph A t l b := by
  induction n generalizing p with
  | zero => exact ⟨p,hp,by simpa [Tail] using h⟩
  | succ n ih =>
    obtain ⟨x,hx,mx⟩ := least_ord _ (Support.head.mp h)
    have ok : v.safe x := by
      intro f hf
      obtain ⟨U,F,_,s,r⟩ := v.test f hf t
      obtain ⟨q,hq⟩ := preimage p (fun z hz => hp z hz f hf)
      obtain ⟨c,hc⟩ := hb f hf
      have u := (s.tail _ _ _).mp h
      rw [← hq,hc] at u
      obtain ⟨y,hy,my⟩ := least_ord _ (Support.head.mp ((r.tail q _ c).mpr u))
      refine ⟨y,?_⟩
      rcases OrdinalOrder.tri (J x) (f y) with lt | eq | gt
      · have t' := (s.tail _ _ _).mp hx
        simp only [List.map_append,List.map_cons,List.map_nil,← hq,hc] at t'
        obtain ⟨z,hz,tz⟩ := (r.below q n c y).mpr ⟨J x,lt,t'⟩
        exact False.elim (my z hz tz)
      · exact eq
      · have t' := (r.tail _ _ _).mp hy
        simp only [List.map_append,List.map_cons,List.map_nil,hq,← hc] at t'
        obtain ⟨z,hz,tz⟩ := (s.below p n b x).mpr ⟨f y,gt,t'⟩
        exact False.elim (mx z hz tz)
    apply ih _ _ hx
    intro z hz
    rcases List.mem_append.mp hz with hh | hh
    · exact hp z hh
    · exact (List.mem_singleton.mp hh).symm ▸ ok

theorem enumeration : ∃ a : O → O, Increasing a ∧ ∀ b, (∃ i, a i = b) ↔ v.safe b := by
  obtain ⟨h,hh,ok⟩ := v.supply
  exact enumerate_from h hh (fun i f hf => ⟨h i,ok i f hf⟩)

noncomputable def cut : Cut J :=
  ⟨v.future,Classical.choose v.enumeration,v.strict,
    (Classical.choose_spec v.enumeration).1,(Classical.choose_spec v.enumeration).2⟩

theorem shift_value (t : Code G O) :
    A.shift v.cut.enum (A.denote t) = A.denote {t with os := t.os.map v.cut.enum} := by
  rw [A.shift_term _ v.cut.asc]
  simp only [Model.indexed,Model.denote,Function.comp_apply,Term.sub,List.map_map]

/-- A term has a representation on the cut precisely when its
ordinal value is in the cut. -/
theorem range (b : O) :
    (∃ z, A.shift v.cut.enum z = A.ord b) ↔ v.safe b := by
  constructor
  · rintro ⟨z,hz⟩
    rw [← A.rep_eq z,v.shift_value] at hz
    apply v.closed (A.rep z) _ b _ hz
    intro x hx
    obtain ⟨i,_,hi⟩ := List.mem_map.mp hx
    exact (v.cut.exactRange _).mp ⟨i,hi⟩
  · intro hb
    let t := A.rep (A.ord b)
    have start : Tail (graph A t) [] t.os.length b := ⟨t.os,rfl,A.rep_eq _⟩
    obtain ⟨l,hs,h⟩ := v.supported t hb _ _ (fun _ h => by cases h) start
    have lift : ∀ x ∈ l, ∃ y, id x = v.cut.enum y := by
      intro x hx
      obtain ⟨y,hy⟩ := (v.cut.exactRange _).mpr (hs x hx)
      exact ⟨y,hy.symm⟩
    obtain ⟨p,hp⟩ := preimage l lift
    rw [List.map_id] at hp
    refine ⟨A.denote {t with os := p},?_⟩
    rw [v.shift_value]
    change A.denote {t with os := p.map v.cut.enum} = A.ord b
    rw [hp]
    exact h

theorem shift_ord (D : A.OrdinarySyntax) (b : O) :
    A.shift v.cut.enum (A.ord b) = A.ord (v.cut.enum b) := by
  let s := A.shift v.cut.enum
  have ord (z : A.K) : (∃ x, z = A.ord x) ↔ ∃ y, s z = A.ord y := by
    rw [← A.ordinal,← A.ordinal]
    exact A.shift_elementary _ v.cut.asc 1 [z]
  have hits (x : O) : ∃ i, s (A.ord x) = A.ord (v.cut.enum i) := by
    obtain ⟨y,hy⟩ := (ord (A.ord x)).mp ⟨x,rfl⟩
    obtain ⟨i,hi⟩ := (v.cut.exactRange y).mpr ((v.range y).mp ⟨_,hy⟩)
    exact ⟨i,hi.symm ▸ hy⟩
  let r := fun x => Classical.choose (hits x)
  have eq (x) : s (A.ord x) = A.ord (v.cut.enum (r x)) := Classical.choose_spec (hits x)
  have inc : Increasing r := by
    intro x y lt
    have typed : ∀ z ∈ [A.ord x,A.ord y], A.ordinary z := by
      intro z hz
      simp at hz
      rcases hz with rfl | rfl
      · exact D.ord _
      · exact D.ord _
    have h := (A.shift_restrict _ v.cut.asc 0 _ typed).mp ((D.order x y).mpr lt)
    change A.holdsD 0 [s (A.ord x),s (A.ord y)] at h
    rw [eq,eq,D.order] at h
    exact reflects v.cut.asc h
  have onto (y) : ∃ x, r x = y := by
    obtain ⟨z,hz⟩ := (v.range _).mpr ((v.cut.exactRange _).mp ⟨y,rfl⟩)
    obtain ⟨x,rfl⟩ := (ord z).mpr ⟨_,hz⟩
    exact ⟨x,inc_inj v.cut.asc (D.ordInj ((eq x).symm.trans hz))⟩
  exact (eq b).trans (congrArg (A.ord ∘ v.cut.enum) (increasing_onto_id inc onto b))

theorem hull (D : A.OrdinarySyntax) : HullTest A v.cut.enum := by
  intro t b
  rw [← v.shift_ord D,← A.shift_term _ v.cut.asc]
  exact ⟨congrArg _,fun h => A.shift_inj _ v.cut.asc h⟩

end Vertex

variable [OrdinalOrder O] {p : Pair G H}

structure LocalComparison (w : Span A B p) where
  src : Vertex A w.left
  tgt : Vertex B w.right
  step : src.future w.right
  trans : ∀ f, tgt.future f → src.future f
  kStar : O → O
  leftMarker : ∀ a, w.left (A.k a) = kStar (w.left a)
  rightMarker : ∀ a, w.right (B.k a) = kStar (w.right a)

noncomputable def LocalComparison.comparison {w : Span A B p} (c : LocalComparison w)
    (D : A.OrdinarySyntax) (E : B.OrdinarySyntax) : HullComparison w :=
  ⟨c.src.cut,c.tgt.cut,⟨c.step,c.trans⟩,c.src.hull D,c.tgt.hull E,
    c.kStar,c.leftMarker,c.rightMarker⟩

structure System.Tests (S : System O) where
  syntaxD : ∀ x, (S.m x).OrdinarySyntax
  tests : ∀ {x y} (e : S.step x y) a, LocalComparison (S.span e a)

noncomputable def System.Tests.inputs {S : System O} (T : S.Tests) : S.Inputs :=
  ⟨T.syntaxD,fun {x y} e a => (T.tests e a).comparison (T.syntaxD x) (T.syntaxD y)⟩

/-- The conditional sealing result using the elementary tests at each
vertex. The two hull equations and both cut enumerations are theorems. -/
theorem question_from_support (S : System O) (T : S.Tests) (R : ∀ x, RealData (S.g x)) :
    ∃ d π, S.FullSealing T.inputs R d π :=
  question1_20 S T.inputs R

end Sealing.Positive
