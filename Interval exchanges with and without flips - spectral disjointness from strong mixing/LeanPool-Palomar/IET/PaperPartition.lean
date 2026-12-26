module
public import IET.Statement

/-! # Concrete finite partitions, with either sign on every piece

This entry point asks only for geometric data. The caller need not establish
measure preservation, invertibility on L², or the local signed-cut condition.
The map is the canonical representative, zero off the interiors. All the
conclusions are unchanged by modifying its values on the excluded cuts.
-/

@[expose] public section
noncomputable section
namespace IET
open MeasureTheory Set Filter Mixing
open scoped Classical Topology ENNReal InnerProductSpace

def branch (flip : Bool) (d x : ℝ) := (if flip then -x else x) + d

structure Partition (ι : Type*) (a b : ℝ) where
  lt : a < b
  src : ι → Set ℝ
  dst : ι → Set ℝ
  flip : ι → Bool
  offset : ι → ℝ
  interior : ∀ i, IsOpen (src i)
  measurable : ∀ i, MeasurableSet (dst i)
  source : ∀ i, src i ⊆ Ioo a b
  target : ∀ i, dst i ⊆ Ioo a b
  separated : Pairwise (fun i j => Disjoint (src i) (src j))
  injective : Pairwise (fun i j => Disjoint (dst i) (dst j))
  cuts : (Ioo a b \ ⋃ i, src i).Finite
  gaps : (Ioo a b \ ⋃ i, dst i).Finite
  exchange : ∀ i, (branch (flip i) (offset i)) ⁻¹' (dst i) = src i

def lengthLaw (a b : ℝ) : Measure ℝ :=
  (ENNReal.ofReal (b-a))⁻¹ • volume.restrict (Ioo a b)

namespace Partition
variable {ι : Type*} [Fintype ι] {a b : ℝ} (P : Partition ι a b)

def map (x : ℝ) := ∑ i, (P.src i).indicator (branch (P.flip i) (P.offset i)) x

def inverse (y : ℝ) := ∑ i, (P.dst i).indicator
  (fun z => if P.flip i then P.offset i - z else z - P.offset i) y

theorem map_meas : Measurable P.map := by
  apply Finset.measurable_fun_sum
  intro i _
  apply Measurable.indicator _ (P.interior i).measurableSet
  unfold branch
  cases P.flip i <;> simp <;> fun_prop

theorem inverse_meas : Measurable P.inverse := by
  apply Finset.measurable_fun_sum
  intro i _
  apply Measurable.indicator _ (P.measurable i)
  cases P.flip i <;> simp <;> fun_prop

theorem value {x : ℝ} {i : ι} (hx : x ∈ P.src i) :
    P.map x = branch (P.flip i) (P.offset i) x := by
  unfold map
  rw [Finset.sum_eq_single i,indicator_of_mem hx]
  · exact fun j _ hj => indicator_of_notMem
      (fun h => disjoint_left.mp (P.separated hj) h hx) _
  · simp

theorem recovers {x : ℝ} {i : ι} (hx : x ∈ P.src i) : P.inverse (P.map x) = x := by
  have hy : P.map x ∈ P.dst i := by
    rw [P.value hx]
    exact (show x ∈ branch (P.flip i) (P.offset i) ⁻¹' P.dst i by rw [P.exchange]; exact hx)
  unfold inverse
  rw [Finset.sum_eq_single i,indicator_of_mem hy]
  · rw [P.value hx]
    unfold branch
    cases P.flip i <;> simp
  · exact fun j _ hj => indicator_of_notMem
      (fun h => disjoint_left.mp (P.injective hj) h hy) _
  · simp

theorem signed : Signed a b P.map := by
  let A := ⋃ i, ⋃ (_ : P.flip i = true), P.src i
  have hm : MeasurableSet A :=
    MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => (P.interior i).measurableSet
  refine ⟨A,hm,_,P.cuts,?_⟩
  intro x hx hn
  obtain ⟨i,hi⟩ := mem_iUnion.mp (by
    by_contra he
    exact hn ⟨hx,he⟩)
  have ht (y) (hy : y ∈ P.src i) : y ∈ A ↔ P.flip i = true := by
    simp only [A,mem_iUnion]
    constructor
    · rintro ⟨j,hj,h⟩
      have : j = i := by
        by_contra he
        exact disjoint_left.mp (P.separated he) h hy
      exact this ▸ hj
    exact fun h => ⟨i,h,hy⟩
  refine ⟨P.offset i,?_⟩
  filter_upwards [(P.interior i).mem_nhds hi] with y hy
  exact ⟨(ht y hy).trans (ht x hi).symm,by simp only [P.value hy,branch,ht x hi]⟩

omit [Fintype ι] in
theorem branch_map (s : Bool) (d : ℝ) : MeasurePreserving (branch s d) volume volume := by
  cases s with
  | true =>
    have he : branch true d = fun x => d - x := by funext x; simp [branch]; ring
    rw [he]
    exact volume.measurePreserving_sub_left _
  | false =>
    have he : branch false d = fun x => x + d := by funext x; simp [branch]
    rw [he]
    exact ⟨by fun_prop,map_add_right_eq_self _ _⟩

omit [Fintype ι] in
theorem full {U : Set ℝ} (h : (Ioo a b \ U).Finite) :
    ∀ᵐ x ∂volume.restrict (Ioo a b), x ∈ U := by
  have h' : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ Ioo a b \ U := by
    simpa only [ae_iff,not_not,Set.ofPred_mem_eq] using h.measure_zero (μ := volume)
  filter_upwards [ae_restrict_mem (measurableSet_Ioo (a := a) (b := b)),
    ae_restrict_of_ae h'] with x hx hn
  exact of_not_not fun h => hn ⟨hx,h⟩

theorem preserves : MeasurePreserving P.map (lengthLaw a b) (lengthLaw a b) := by
  apply MeasurePreserving.smul_measure
  let μ := (volume : Measure ℝ).restrict (Ioo a b)
  have h (i) : (μ.restrict (P.src i)).map P.map = μ.restrict (P.dst i) := by
    have he : P.map =ᵐ[μ.restrict (P.src i)] branch (P.flip i) (P.offset i) :=
      (ae_restrict_mem (P.interior i).measurableSet).mono fun _ hi => P.value hi
    rw [Measure.map_congr he]
    unfold μ
    rw [Measure.restrict_restrict_of_subset (P.source i),
      Measure.restrict_restrict_of_subset (P.target i),← P.exchange i]
    exact ((branch_map _ _).restrict_preimage (P.measurable i)).map_eq
  refine ⟨P.map_meas,?_⟩
  ext A hA
  rw [Measure.map_apply P.map_meas hA]
  have hs := Measure.restrict_iUnion_apply (μ := μ) (s := P.src) P.separated
    (fun i => (P.interior i).measurableSet) (hA.preimage P.map_meas)
  have ht := Measure.restrict_iUnion_apply (μ := μ) (s := P.dst) P.injective P.measurable hA
  rw [Measure.restrict_eq_self_of_ae_mem (full P.cuts)] at hs
  rw [Measure.restrict_eq_self_of_ae_mem (full P.gaps)] at ht
  rw [hs,ht]
  apply tsum_congr
  intro i
  rw [← Measure.map_apply P.map_meas hA,h]

theorem model : IntervalModel a b (lengthLaw a b) P.map := by
  have hp : IsProbabilityMeasure (lengthLaw a b) := by
    constructor
    simp only [lengthLaw,Measure.smul_apply,Measure.restrict_apply MeasurableSet.univ,
      univ_inter,Real.volume_Ioo,smul_eq_mul]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (sub_pos.mpr P.lt)).ne'
      ENNReal.ofReal_ne_top
  refine ⟨P.lt,⟨_,rfl⟩,hp,P.preserves,P.inverse,P.inverse_meas,?_⟩
  apply Measure.ae_smul_measure
  filter_upwards [full P.cuts] with x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  exact P.recovers hi

end Partition
end IET
end
