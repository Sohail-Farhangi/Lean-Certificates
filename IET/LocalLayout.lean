module

public import IET.ChartLayout

/-! # The measure-preserving exchange associated to a finite layout -/

@[expose] public section
noncomputable section

namespace IET.Chart.Layout

open Filter MeasureTheory Set IET.Compress
open scoped Topology Function

variable {ι : Type} [Fintype ι] (L : Layout ι)

def src (i : ι) := Ioo (L.x i) (L.x i + L.w i)
def dst (i : ι) := Ioo (L.y i) (L.y i + L.w i)

theorem src_meas (i : ι) : MeasurableSet (L.src i) := measurableSet_Ioo
theorem dst_meas (i : ι) : MeasurableSet (L.dst i) := measurableSet_Ioo
theorem src_sub (i : ι) : L.src i ⊆ Ioo (0:ℝ) 1 :=
  Ioo_subset_Ioo (L.domain i).1 (L.domain i).2
theorem dst_sub (i : ι) : L.dst i ⊆ Ioo (0:ℝ) 1 :=
  Ioo_subset_Ioo (L.target i).1 (L.target i).2

theorem src_length (i : ι) : uniform.real (L.src i) = L.w i := by
  exact (Return.cell_length (p := (L.x i, L.x i + L.w i))
    (lt_add_of_pos_right _ (L.pos i)) (L.src_sub i)).trans (add_sub_cancel_left _ _)

theorem dst_length (i : ι) : uniform.real (L.dst i) = L.w i := by
  exact (Return.cell_length (p := (L.y i, L.y i + L.w i))
    (lt_add_of_pos_right _ (L.pos i)) (L.dst_sub i)).trans (add_sub_cancel_left _ _)

theorem cover_of_length (D : ι → Set ℝ) (hm : ∀ i, MeasurableSet (D i))
    (hd : Pairwise (Disjoint on D)) (hw : ∀ i, uniform.real (D i) = L.w i) :
    ∀ᵐ y ∂uniform, y ∈ ⋃ i, D i := by
  have := uniform_prob
  rw [ae_mem_iff_measure_eq (MeasurableSet.iUnion hm).nullMeasurableSet]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change uniform.real (⋃ i, D i) = _
  rw [measureReal_iUnion_fintype hd hm]
  simp_rw [hw]
  simp [L.sum]

theorem cover : ∀ᵐ y ∂uniform, y ∈ ⋃ i, L.src i :=
  L.cover_of_length L.src L.src_meas L.disjoint L.src_length

theorem cover_dst : ∀ᵐ y ∂uniform, y ∈ ⋃ i, L.dst i :=
  L.cover_of_length L.dst L.dst_meas L.disjoint_image L.dst_length

def map (z : ℝ) := ∑ i, (L.src i).indicator (fun t => t + (L.y i - L.x i)) z
def inv (z : ℝ) := ∑ i, (L.dst i).indicator (fun t => t - (L.y i - L.x i)) z

theorem map_meas : Measurable L.map := by
  apply Finset.measurable_fun_sum
  exact fun i _ => (measurable_id.add_const _).indicator (L.src_meas i)

theorem inv_meas : Measurable L.inv := by
  apply Finset.measurable_fun_sum
  exact fun i _ => (measurable_id.sub_const _).indicator (L.dst_meas i)

theorem on_src {z : ℝ} {i : ι} (hz : z ∈ L.src i) :
    L.map z = z + (L.y i - L.x i) := by
  unfold map
  rw [Finset.sum_eq_single i, indicator_of_mem hz]
  · intro j _ hne
    exact indicator_of_notMem (fun h => disjoint_left.mp (L.disjoint hne) h hz) _
  · simp

theorem on_dst {z : ℝ} {i : ι} (hz : z ∈ L.dst i) :
    L.inv z = z - (L.y i - L.x i) := by
  unfold inv
  rw [Finset.sum_eq_single i, indicator_of_mem hz]
  · intro j _ hne
    exact indicator_of_notMem (fun h => disjoint_left.mp (L.disjoint_image hne) h hz) _
  · simp

theorem shift_iff (i : ι) (z : ℝ) :
    z + (L.y i - L.x i) ∈ L.dst i ↔ z ∈ L.src i := by
  simp only [src, dst, mem_Ioo]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem inverse : L.inv ∘ L.map =ᵐ[uniform] id := by
  filter_upwards [L.cover] with z hz
  obtain ⟨i,hi⟩ := mem_iUnion.mp hz
  rw [Function.comp_apply, L.on_src hi, L.on_dst ((L.shift_iff i z).mpr hi), id_eq]
  ring

theorem map_letter (i : ι) :
    (uniform.restrict (L.src i)).map L.map = uniform.restrict (L.dst i) := by
  have he : L.map =ᵐ[uniform.restrict (L.src i)] (· + (L.y i - L.x i)) :=
    (ae_restrict_mem (L.src_meas i)).mono fun _ h => L.on_src h
  have hp : (· + (L.y i - L.x i)) ⁻¹' L.dst i = L.src i :=
    Set.ext (L.shift_iff i)
  rw [Measure.map_congr he, uniform, Measure.restrict_restrict_of_subset (L.src_sub i),
    Measure.restrict_restrict_of_subset (L.dst_sub i), ← hp,
    ← Measure.restrict_map (by fun_prop) (L.dst_meas i), map_add_right_eq_self]

theorem preserves : MeasurePreserving L.map uniform uniform := by
  refine ⟨L.map_meas, ?_⟩
  ext A hA
  rw [Measure.map_apply L.map_meas hA]
  have hs := Measure.restrict_iUnion_apply (μ := uniform) (s := L.src) L.disjoint
    L.src_meas (hA.preimage L.map_meas)
  have ht := Measure.restrict_iUnion_apply (μ := uniform) (s := L.dst) L.disjoint_image L.dst_meas hA
  rw [Measure.restrict_eq_self_of_ae_mem L.cover] at hs
  rw [Measure.restrict_eq_self_of_ae_mem L.cover_dst] at ht
  rw [hs, ht]
  apply tsum_congr
  intro i
  rw [← Measure.map_apply L.map_meas hA, L.map_letter]

theorem model : IntervalModel 0 1 uniform L.map :=
  ⟨zero_lt_one, ⟨1, by rw [one_smul]⟩, uniform_prob, L.preserves, L.inv, L.inv_meas, L.inverse⟩

theorem onto : Function.Surjective (IET.pull L.preserves) :=
  IET.pull_surjective L.preserves L.inv_meas L.inverse

end IET.Chart.Layout

end
