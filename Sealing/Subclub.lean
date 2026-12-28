import Sealing.Question

/-!
The generating markers of the family model form a distinguished
subclass of the ordinary indiscernibles. Closedness, unboundedness and
club intersection are supplied by the set-theoretic construction. From
one point of intersection with Fix(i) we derive the fixed-point law
at every family marker, and the exact image of this subclass.
-/
namespace Sealing.Positive
universe u
variable {O : Type u} [LT O] {G : Ground.{u}}

namespace Model
variable (A : Model O G)

theorem shift_sharp {f : O → O} (hf : Increasing f) : A.shift f A.sharp = A.sharp := by
  apply A.uniqueSharp
  intro n
  have h := (A.shift_elementary f hf _ _).mp (A.scheme n)
  simpa only [List.map_cons,List.map_nil,A.shift_gamma f hf] using h

theorem shift_marker {f : O → O} (hf : Increasing f) (a) :
    A.shift f (A.ord (A.k a)) = A.ord (A.k (f a)) := by
  have h := A.shift_term f hf ⟨3,[],[],[a]⟩
  simpa [denote,indexed,Term.sub,A.ordTerm] using h

theorem fixed_iff {f : O → O} (hf : Increasing f) (a) :
    A.i (A.k a) = A.k a ↔ A.i (A.k (f a)) = A.k (f a) := by
  rw [← A.position, ← A.position,A.shift_elementary f hf]
  simp only [List.map_cons,List.map_nil,A.shift_sharp hf,A.shift_gamma f hf,A.shift_marker hf]

/-- In Ord take zero and the maps ξ ↦ a + ξ. -/
structure MarkerData (A : Model O G) where
  zero : O
  start : ∀ a, ∃ f : O → O, Increasing f ∧ f zero = a
  meet : ∃ c, A.i (A.k c) = A.k c
  inc : Increasing A.k

theorem fixed (q : A.MarkerData) (a : O) : A.i (A.k a) = A.k a := by
  obtain ⟨b,hb⟩ := q.meet
  obtain ⟨f,hf,h⟩ := q.start b
  obtain ⟨g,hg,k⟩ := q.start a
  rw [← h] at hb
  rw [← k]
  exact (A.fixed_iff hg _).mp ((A.fixed_iff hf _).mpr hb)

def distinguished (v : A.D) := ∃ a, v.val = A.ord (A.k a)

end Model

variable [OrdinalOrder O]

/-- A bijection on the named subclasses, without surjectivity on the
whole generating classes. The final conjunct is an exact range identity. -/
theorem subclub (S : System O) (I : S.Inputs) (M : ∀ x, (S.m x).MarkerData) :
    (∀ x, Increasing (S.m x).k ∧ ∀ a, (S.m x).i ((S.m x).k a) = (S.m x).k a) ∧
    ∀ {x y} (e : S.step x y), Function.Injective (S.d I e) ∧
      (∀ a, (S.d I e ⟨(S.m x).ord ((S.m x).k a),(I.syntaxD x).ord _⟩).val =
        (S.m y).ord ((S.m y).k a)) ∧
      (∀ t, (S.m y).distinguished t ↔ ∃ v, (S.m x).distinguished v ∧ S.d I e v = t) := by
  refine ⟨fun x => ⟨(M x).inc,(S.m x).fixed (M x)⟩,?_⟩
  intro x y e
  have inj : Function.Injective (S.d I e) := by
    intro a b h
    apply Subtype.ext
    apply (S.isLift e).injective
    rw [← S.restricts I e a, ← S.restricts I e b,h]
  have image (v : (S.m x).D) (a) (h : v.val = (S.m x).ord ((S.m x).k a)) :
      (S.d I e v).val = (S.m y).ord ((S.m y).k a) := by
    rw [S.restricts I e v,h,(S.isLift e).familyIndex]
  refine ⟨inj,fun a => image _ a rfl,fun t => ⟨?_,?_⟩⟩
  · rintro ⟨a,ha⟩
    let v : (S.m x).D := ⟨(S.m x).ord ((S.m x).k a),(I.syntaxD x).ord _⟩
    exact ⟨v,⟨a,rfl⟩,Subtype.ext ((image v a rfl).trans ha.symm)⟩
  · rintro ⟨v,⟨a,h⟩,rfl⟩
    exact ⟨a,image v a h⟩

end Sealing.Positive
