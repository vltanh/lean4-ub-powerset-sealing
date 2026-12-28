import Sealing.Branches
import Sealing.Homogeneity

/-!
The descent argument for Proposition 3.2. No surjectivity on sets of reals
or codes is assumed. In fact the two implications transferred here require
no coverage by the trees in W. The version with coverage also supplies
the local classifiers used in the proof of coherence.
-/
namespace Sealing.Positive
universe u
variable {W M : Ground.{u}} {L T I S : Type u}

/-- The fragment for formulas with a family parameter and one code variable.
In particular, 'allCodes' ranges over the codes of the receiving universe. -/
inductive Test where
  | inFamily
  | certificate (s : Bool)
  | neg (a : Test)
  | imp (a b : Test)
  | allCodes (a : Test)

def Test.eval (c : Chart W L T) (Y : W.Fam) : Test → Stream L → Prop
  | .inFamily, x => W.mem Y (c.decode x)
  | .certificate s, x => c.has s x
  | .neg a, x => ¬ a.eval c Y x
  | .imp a b, x => a.eval c Y x → b.eval c Y x
  | .allCodes a, _ => ∀ z, c.input z → a.eval c Y z

/-- Closed sentences use a quantified variable (there is no need to
choose a default code in either model). -/
def Sentence (c : Chart W L T) (Y : W.Fam) (a : Test) : Prop :=
  ∀ z, c.input z → a.eval c Y z

structure Tower (W M : Ground.{u}) where
  point : W.Point → M.Point
  family : W.Fam → M.Fam
  gamma : ∀ p, M.ub (point p) ↔ W.ub p
  member : ∀ Y p, M.mem (family Y) (point p) ↔ W.mem Y p
  definable : ∀ Y, M.adm (family Y) ↔ W.adm Y

theorem Tower.injective (j : Tower W M) {F H} (eq : j.family F = j.family H) :
    F = H := by
  apply W.ext
  intro p
  rw [← j.member, ← j.member, eq]

/-- Two dictionaries on the same real universe. The inputs describe
each decoder separately and give a level comparison at each real. -/
structure DecodeData (M : Ground.{u}) (c : Chart M L T) (m : Chart M I S)
    (f : L → I) where
  R : Type u
  X : Type u
  Y : Type u
  members : M.Point → R → Prop
  ext : Function.Injective members
  valid : Stream L → Prop
  targetValid : Stream I → Prop
  arity : ∀ x, c.input x → (valid x ↔ targetValid (f ∘ x))
  source : Stream L → R → Chain X
  target : Stream I → R → Chain Y
  readSource : ∀ x, c.input x →
    members (c.decode x) = (fun r => valid x ∧ (source x r).good)
  readTarget : ∀ z, m.input z →
    members (m.decode z) = (fun r => targetValid z ∧ (target z r).good)
  compare : ∀ x, c.input x → ∀ r, valid x → ChainCopy (source x r) (target (f ∘ x) r)

theorem DecodeData.agree {c : Chart M L T} {m : Chart M I S} {f : L → I}
    (a : DecodeData M c m f) (x) (hx : c.input x) (hy : m.input (f ∘ x)) :
    m.decode (f ∘ x) = c.decode x := by
  apply a.ext
  rw [a.readSource x hx, a.readTarget _ hy]
  exact (decode_equal (a.arity x hx) _ _ (a.compare x hx)).symm

/-- Raw data before descent. 'forced' tests an old UB set by the
collapse forcing relation. 'star' is the companion's computed family.
The companion and tower target have a common pointclass and family
universe, but different decoding dictionaries. -/
structure Descent (W M : Ground.{u}) where
  L : Type u
  T : Type u
  I : Type u
  S : Type u
  j : Tower W M
  w : Chart W L T
  c : Chart M L T
  m : Chart M I S
  star : Family M
  trace : W.Fam
  forced : W.Point → Prop
  separation : ∀ p, W.mem trace p ↔ W.ub p ∧ forced p
  decision : ∀ p, W.ub p → (forced p ↔ M.mem star.val (j.point p))
  oldInput : ∀ x, w.input x → c.input x
  oldWitness : ∀ y, w.witness y → c.witness y
  sameTrees : w.trees = c.trees
  transfer : ∀ (F : W.Fam) (φ : Test), Sentence w F φ ↔ Sentence m (j.family F) φ
  lift : Copy c.trees m.trees
  inputClosure : ∀ x, c.input x → m.input (lift.input ∘ x)
  witnessClosure : ∀ y, c.witness y → m.witness (lift.witness ∘ y)
  oldImage : ∀ x, w.input x → m.decode (lift.input ∘ x) = j.point (w.decode x)
  dictionary : DecodeData M c m lift.input
  stages : StageData c star.val

namespace Descent
variable (d : Descent W M)

theorem newDecode (x) (hx : d.c.input x) :
    d.m.decode (d.lift.input ∘ x) = d.c.decode x :=
  d.dictionary.agree x hx (d.inputClosure x hx)

theorem oldDecode (x) (hx : d.w.input x) :
    d.c.decode x = d.j.point (d.w.decode x) :=
  (d.newDecode _ (d.oldInput x hx)).symm.trans (d.oldImage _ hx)

theorem trace_iff (p : W.Point) :
    W.mem d.trace p ↔ M.mem d.star.val (d.j.point p) := by
  rw [d.separation]
  constructor
  · exact fun ⟨h,t⟩ => (d.decision p h).mp t
  · intro t
    have h := (d.j.gamma p).mp (M.subset _ _ t)
    exact ⟨h, (d.decision p h).mpr t⟩

theorem only_candidate {F : W.Fam} (h : d.j.family F = d.star.val) :
    F = d.trace := by
  apply W.ext
  intro p
  rw [d.trace_iff, ← d.j.member, h]

/-- Soundness for arbitrary old codes, even if they decode outside Γ. -/
theorem old_sound {x s} (hx : d.w.input x) (b : d.w.has s x) :
    Verdict s (W.mem d.trace (d.w.decode x)) := by
  obtain ⟨y, hy, hb⟩ := b
  rw [d.sameTrees] at hb
  have hit := d.stages.correct.sound x s (d.oldInput x hx) ⟨y,d.oldWitness y hy,hb⟩
  rw [d.oldDecode x hx] at hit
  exact hit.trans (d.trace_iff _).symm

/-- This stronger conclusion is only used when comparing different towers. -/
theorem saturation (total : ∀ x, d.w.input x → ∃ s, d.w.has s x)
    (x) (hx : d.w.input x) : W.mem d.trace (d.w.decode x) ↔ d.w.has true x := by
  constructor
  · intro hm
    obtain ⟨s,hs⟩ := total x hx
    have eq := (d.old_sound hx hs).mpr hm
    exact eq ▸ hs
  · exact fun hs => (d.old_sound hx hs).mp rfl

theorem target_sound {z s} (hz : d.m.input z) (b : d.m.has s z) :
    Verdict s (M.mem (d.j.family d.trace) (d.m.decode z)) := by
  cases s with
  | true =>
    let φ := Test.imp (.certificate true) .inFamily
    have h : Sentence d.w d.trace φ :=
      fun _ ha hb => (d.old_sound ha hb).mp rfl
    exact ⟨fun _ => (d.transfer d.trace φ).mp h z hz b, fun _ => rfl⟩
  | false =>
    let φ := Test.imp (.certificate false) (.neg .inFamily)
    have h : Sentence d.w d.trace φ := by
      intro x ha hb hm
      have bad : false = true := (d.old_sound ha hb).mpr hm
      cases bad
    exact ⟨(fun h => by cases h), fun hm => False.elim ((d.transfer d.trace φ).mp h z hz b hm)⟩

/-- A branch may be new. Only images of individual coordinates and
the finite node predicate are needed. -/
theorem lifted_sign {x s} (hx : d.c.input x) (b : d.c.has s x) :
    Verdict s (M.mem (d.j.family d.trace) (d.c.decode x)) := by
  obtain ⟨y, hy, hb⟩ := b
  have up : d.m.has s (d.lift.input ∘ x) :=
    ⟨_, d.witnessClosure y hy, d.lift.branch hb⟩
  have h := d.target_sound (d.inputClosure x hx) up
  rw [d.newDecode x hx] at h
  exact h

theorem range_identity : d.j.family d.trace = d.star.val := by
  apply M.ext
  intro p
  by_cases hp : M.ub p
  · obtain ⟨x,hx,rfl⟩ := d.stages.correct.covers p hp
    obtain ⟨s,hs⟩ := d.stages.correct.total x hx
    exact (d.lifted_sign hx hs).symm.trans (d.stages.correct.sound x s hx hs)
  · exact ⟨fun h => False.elim (hp (M.subset _ _ h)),
      fun h => False.elim (hp (M.subset _ _ h))⟩

theorem admissible : W.adm d.trace := by
  apply (d.j.definable d.trace).mp
  rw [d.range_identity]
  exact d.star.property

def value : Family W := ⟨d.trace, d.admissible⟩

end Descent

/-- One trace in W, arbitrarily many choices of tower and companion. -/
structure Presentations (W : Ground.{u}) where
  Index : Type u
  base : Index
  Target : Index → Ground.{u}
  data : ∀ i, Descent W (Target i)
  test : ∀ i p, W.ub p → ((data i).forced p ↔ (data base).forced p)

theorem proposition3_2 (p : Presentations W) :
    W.adm (p.data p.base).trace ∧
    (∀ i, (p.data i).j.family (p.data p.base).trace = (p.data i).star.val) ∧
    (∀ i F, (p.data i).j.family F = (p.data i).star.val → F = (p.data p.base).trace) := by
  have eq : ∀ i, (p.data i).trace = (p.data p.base).trace := by
    intro i
    apply W.ext
    intro x
    rw [(p.data i).separation, (p.data p.base).separation]
    exact ⟨fun ⟨h,b⟩ => ⟨h,(p.test i x h).mp b⟩, fun ⟨h,b⟩ => ⟨h,(p.test i x h).mpr b⟩⟩
  refine ⟨(p.data p.base).admissible, ?_, ?_⟩
  · intro i
    rw [← eq i]
    exact (p.data i).range_identity
  · exact fun i F h => ((p.data i).only_candidate h).trans (eq i)

/-- A comparison may first enlarge the alphabet, keeping the forced
test on old points. Projection on the pullback chart is reflected into
the inner universe by section ranks. This hypothesis involves only
branches and dictionaries, not membership in the family image. -/
structure Recode (d : Descent W M) (A B : Type u) where
  data : Descent W M
  test : ∀ p, W.ub p → (data.forced p ↔ d.forced p)
  chart : Chart W A B
  code : Stream A → Stream data.L
  valid : ∀ x, chart.input x → data.w.input (code x)
  decode : ∀ x, chart.input x → data.w.decode (code x) = chart.decode x
  project : ∀ x s, chart.input x → chart.has s x → data.w.has s (code x)
  covers : chart.covers
  total : ∀ x, chart.input x → ∃ s, chart.has s x

theorem Recode.classifier {d : Descent W M} (r : Recode d L T) :
    Classifies r.chart d.trace := by
  have he : r.data.trace = d.trace := by
    apply W.ext
    intro p
    rw [r.data.separation, d.separation]
    exact ⟨fun ⟨h,b⟩ => ⟨h,(r.test p h).mp b⟩, fun ⟨h,b⟩ => ⟨h,(r.test p h).mpr b⟩⟩
  refine ⟨r.covers, r.total, ?_⟩
  intro x s hx b
  have h := r.data.old_sound (r.valid x hx) (r.project x s hx b)
  rwa [he, r.decode x hx] at h

/-- A common alphabet and ground ranks on two products are the inputs
to independence and to composition. The two tower targets may differ. -/
structure Overlap {N : Ground.{u}} (d : Descent W M) (e : Descent W N) where
  A : Type u
  B : Type u
  C : Type u
  left : Recode d A B
  right : Recode e A C
  shared : ∀ x, left.chart.input x →
    right.chart.input x ∧ right.chart.decode x = left.chart.decode x
  ranks : CrossRank left.chart.trees right.chart.trees

theorem Overlap.equal {N : Ground.{u}} {d : Descent W M} {e : Descent W N}
    (o : Overlap d e) : d.trace = e.trace :=
  Comparison.equal ⟨o.A,o.B,o.C,o.left.chart,o.right.chart,
    o.left.classifier,o.right.classifier,o.shared,o.ranks⟩

/-- An unseen nonempty singleton cannot be a tower family value.
The only extra transfer used here is preservation of nonemptiness. -/
theorem outside_range (j : Tower W M) (p : M.Point) (Y : Family M)
    (singleton : ∀ x, M.mem Y.val x ↔ x = p)
    (fresh : ∀ x, W.ub x → j.point x ≠ p)
    (reflects : ∀ F, (∃ q, M.mem (j.family F) q) → ∃ x, W.mem F x) :
    ¬ ∃ F, j.family F = Y.val := by
  rintro ⟨F,h⟩
  obtain ⟨x,hx⟩ := reflects F ⟨p, by rw [h]; exact (singleton p).mpr rfl⟩
  have he := (j.member F x).mpr hx
  rw [h] at he
  exact fresh x (W.subset F x hx) ((singleton _).mp he)

end Sealing.Positive
