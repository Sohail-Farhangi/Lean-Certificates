module

public import Szemeredi.MomentsRect
public import Szemeredi.GraphFaces

@[expose] public section
noncomputable section
open MeasureTheory Filter Szemeredi.Backward Set
open scoped Topology RealInnerProductSpace
namespace Szemeredi.Moments.Grid
open Szemeredi.Graph (Cell FaceAction box)

variable {Ω J X S : Type*} [mo : MeasurableSpace Ω] [mx : MeasurableSpace X]
  {μ : Measure Ω} {j : J}

/-! ## Finite grids with a distinguished node

Coordinates carry entire faces. The σ-fields below keep the old variables
or both old and new variables at all nodes other than j. -/

structure Box (j : J) (X : Type*) [MeasurableSpace X] where
  val : J → Set X
  meas : ∀ i, MeasurableSet (val i)
  skip : val j = univ

namespace Box

def full (j : J) (X : Type*) [MeasurableSpace X] : Box j X :=
  ⟨fun _ => univ, fun _ => MeasurableSet.univ, rfl⟩

def inter (a b : Box j X) : Box j X :=
  ⟨fun i => a.val i ∩ b.val i, fun i => (a.meas i).inter (b.meas i),
    by simp [a.skip, b.skip]⟩

def shift [Semigroup S] (D : FaceAction S J X) (s : S) (a : Box j X) : Box j X :=
  ⟨fun i => D.act s i ⁻¹' a.val i, fun i => (a.meas i).preimage (D.mp s i).measurable,
    by simp [a.skip]⟩

theorem full_box : box (full j X).val = univ := by
  ext
  simp [box, full]

theorem inter_box (a b : Box j X) : box (a.inter b).val = box a.val ∩ box b.val := by
  ext
  simp [box, inter, forall_and]

theorem mem_boxes (a : Box j X) : box a.val ∈ Szemeredi.Graph.boxes J X :=
  ⟨a.val, a.meas, rfl⟩

theorem measurable [Fintype J] (a : Box j X) : MeasurableSet (box a.val) :=
  Szemeredi.Graph.boxes_gen.meas a.mem_boxes

end Box

abbrev Pair (J X : Type*) := Cell J X × Cell J X

def old (z : Ω → Pair J X) (a : Box j X) : Set Ω :=
  (Prod.fst ∘ z) ⁻¹' box a.val

def both (z : Ω → Pair J X) (a b : Box j X) : Set Ω :=
  old z a ∩ (Prod.snd ∘ z) ⁻¹' box b.val

def pairSets (z : Ω → Pair J X) (j : J) : Set (Set Ω) :=
  {E | ∃ a b : Box j X, E = both z a b}

@[instance_reducible] def oldOthers (z : Ω → Pair J X) (j : J) : MeasurableSpace Ω :=
  MeasurableSpace.generateFrom (Set.range (fun a : Box j X => old z a))

@[instance_reducible] def bothOthers (z : Ω → Pair J X) (j : J) : MeasurableSpace Ω :=
  MeasurableSpace.generateFrom (pairSets z j)

@[instance_reducible] def inputs (z : Ω → Pair J X) : MeasurableSpace Ω :=
  MeasurableSpace.comap (Prod.fst ∘ z) inferInstance

def oldAt (z : Ω → Pair J X) (j : J) (t : Ω) := (z t).1 j

def newAt (z : Ω → Pair J X) (j : J) (t : Ω) := (z t).2 j

variable {z : Ω → Pair J X}

omit mo in
theorem old_meas (a : Box j X) : MeasurableSet[oldOthers z j] (old z a) :=
  MeasurableSpace.measurableSet_generateFrom ⟨a, rfl⟩

omit mo in
theorem both_meas (a b : Box j X) : MeasurableSet[bothOthers z j] (both z a b) :=
  MeasurableSpace.measurableSet_generateFrom ⟨a, b, rfl⟩

omit mo in
theorem old_both : oldOthers z j ≤ bothOthers z j := by
  apply MeasurableSpace.generateFrom_le
  rintro _ ⟨a, rfl⟩
  simpa only [both, Box.full_box, preimage_univ, inter_univ] using
    (both_meas (z := z) a (Box.full j X))

omit mo in
theorem oldAt_le : mx.comap (oldAt z j) ≤ inputs z :=
  MeasurableSpace.comap_le_comap_of_eq_comp _ (measurable_pi_apply j) rfl

omit mo in
theorem both_inter (a b c d : Box j X) :
    both z (a.inter c) (b.inter d) = both z a b ∩ both z c d := by
  simp only [both, old, Box.inter_box, preimage_inter]
  exact inter_inter_inter_comm _ _ _ _

omit mo in
theorem pair_pi : IsPiSystem (pairSets z j) := by
  rintro _ ⟨a, b, rfl⟩ _ ⟨c, d, rfl⟩ _
  exact ⟨a.inter c, b.inter d, (both_inter _ _ _ _).symm⟩

omit mo in
theorem pair_univ : univ ∈ pairSets z j :=
  ⟨Box.full j X, Box.full j X, by simp [both, old, Box.full_box]⟩

variable [Fintype J]

omit mo in
theorem old_inputs : oldOthers z j ≤ inputs z := by
  apply MeasurableSpace.generateFrom_le
  rintro _ ⟨a, rfl⟩
  exact ⟨_, a.measurable, rfl⟩

omit [Fintype J] in
theorem inputs_le (hz : Measurable z) : inputs z ≤ mo :=
  (measurable_fst.comp hz).comap_le

theorem old_le (hz : Measurable z) : oldOthers z j ≤ mo :=
  old_inputs.trans (inputs_le hz)

theorem both_le (hz : Measurable z) : bothOthers z j ≤ mo := by
  apply MeasurableSpace.generateFrom_le
  rintro _ ⟨a, b, rfl⟩
  exact (a.measurable.preimage (measurable_fst.comp hz)).inter
    (b.measurable.preimage (measurable_snd.comp hz))


variable [Semigroup S] (D : FaceAction S J X)

def atTime (z : Ω → Pair J X) (s : S) (a b : Box j X) : Set Ω :=
  old z (a.inter (b.shift D s))

omit mo [Fintype J] in
theorem atTime_meas (a b : Box j X) (s : S) :
    MeasurableSet[oldOthers z j] (atTime D z s a b) :=
  old_meas _

omit mo [Fintype J] in
theorem atTime_inter (a b c d : Box j X) (s : S) :
    atTime D z s (a.inter c) (b.inter d) = atTime D z s a b ∩ atTime D z s c d := by
  ext t
  simp only [atTime, old, mem_preimage, box, mem_ofPred_eq, Box.inter, Box.shift,
    mem_inter_iff, forall_and]
  tauto

variable (μ) [IsProbabilityMeasure μ] (hz : Measurable z)

def tag (a b : Box j X) : Test S μ where
  bound := 1
  old s := ind μ (old_le hz _ (atTime_meas D a b s)) 1
  obs := ind μ (both_le hz _ (both_meas a b)) 1
  oldBound s := by simpa only [norm_one] using
    (ind_bdd (μ := μ) (old_le hz _ (atTime_meas D a b s)) 1)
  obsBound := by simpa only [norm_one] using
    (ind_bdd (μ := μ) (both_le hz _ (both_meas a b)) 1)

omit [Fintype J] [IsProbabilityMeasure μ] [Semigroup S] in
theorem test_eq {a b : Test S μ} (h : a.bound = b.bound)
    (hu : a.old = b.old) (hv : a.obs = b.obs) : a = b := by
  cases a
  cases b
  simp_all

omit [Fintype J] [Semigroup S] in
theorem ind_congr {A B : Set Ω} (ha : MeasurableSet A) (hb : MeasurableSet B)
    (h : A = B) : ind μ ha 1 = ind μ hb 1 := by
  subst B
  rfl

theorem tag_times (a b c d : Box j X) :
    (tag μ D hz a b).times (tag μ D hz c d) = tag μ D hz (a.inter c) (b.inter d) := by
  apply test_eq
  · simp [Test.times, tag]
  · funext s
    refine (prod_unique (Test.old_times _ _ s)
      (ind_inter (old_le hz _ (atTime_meas D a b s))
        (old_le hz _ (atTime_meas D c d s)))).trans ?_
    exact ind_congr μ _ (old_le hz _ (atTime_meas D (a.inter c) (b.inter d) s))
      (atTime_inter D a b c d s).symm
  · refine (prod_unique (Test.obs_times _ _)
      (ind_inter (both_le hz _ (both_meas a b)) (both_le hz _ (both_meas c d)))).trans ?_
    exact ind_congr μ _ (both_le hz _ (both_meas (a.inter c) (b.inter d)))
      (both_inter a b c d).symm

def family (j : J) : Set (Test S μ) := {t | ∃ a b : Box j X, t = tag μ D hz a b}

theorem family_separate (a b : H μ)
    (h : ∀ t ∈ family μ D hz j, ⟪a, t.obs⟫ = ⟪b, t.obs⟫) :
    Q (both_le (j := j) hz) a = Q (both_le (j := j) hz) b := by
  refine separate_of_generator _ rfl pair_pi pair_univ ?_
  rintro _ ⟨c, d, rfl⟩
  exact ⟨both_le hz _ (both_meas c d), h (tag μ D hz c d) ⟨c, d, rfl⟩⟩

end Szemeredi.Moments.Grid
