module
public import IET.ReturnSample

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology
namespace IET.Return
noncomputable section
open Compress

variable {T : ℝ → ℝ} {ι : Type} {b : ℝ}

namespace Sample
variable (S : Sample T ι b)

theorem width_pos (i : ι) : 0 < S.width i :=
  div_pos (sub_pos.mpr (S.D.pos _ (S.mem i))) S.pos

theorem domain (i : ι) : 0 ≤ S.x i ∧ S.x i + S.width i ≤ 1 := by
  have h := bounds (S.D.pos _ (S.mem i)) (S.D.subset _ (S.mem i))
  refine ⟨div_nonneg (sub_nonneg.mpr h.1) S.pos.le, ?_⟩
  unfold x width
  rw [← add_div, div_le_iff₀ S.pos]
  unfold size
  linarith [h.2]

theorem target (i : ι) : 0 ≤ S.y i ∧ S.y i + S.width i ≤ 1 := by
  have h := S.D.imageCell_bounds (S.mem i)
  refine ⟨div_nonneg (sub_nonneg.mpr h.1) S.pos.le, ?_⟩
  unfold y width
  rw [← add_div, div_le_iff₀ S.pos]
  unfold size
  linarith [h.2]

theorem area_eq (i : ι) : S.area i = S.size * (S.height i : ℝ) * S.width i := by
  unfold width area
  field_simp [S.pos.ne']

theorem area_bounds (h : IntervalModel 0 1 uniform T) (i : ι) :
    b * S.width i ≤ S.area i ∧ S.area i ≤ 1 := by
  refine ⟨?_, S.D.area_le h.preserves S.hu S.hv (S.mem i)⟩
  rw [S.area_eq]
  exact mul_le_mul_of_nonneg_right (S.lower _ (S.mem i)) (S.width_pos i).le

def coord (z : ℝ) := S.u + S.size*z

theorem coord_mem (i : ι) (z : ℝ) :
    S.coord z ∈ cell (S.pair i) ↔ z ∈ Ioo (S.x i) (S.x i + S.width i) := by
  unfold coord cell x width
  rw [mem_Ioo, mem_Ioo, ← add_div, div_lt_iff₀ S.pos, lt_div_iff₀ S.pos]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem coord_image (i : ι) (z : ℝ) :
    S.coord z ∈ S.D.imageCell (S.pair i) ↔ z ∈ Ioo (S.y i) (S.y i + S.width i) := by
  unfold coord Family.imageCell y width
  rw [mem_Ioo, mem_Ioo, ← add_div, div_lt_iff₀ S.pos, lt_div_iff₀ S.pos]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem distinct {i j : ι} (hij : i ≠ j) : S.pair i ≠ S.pair j :=
  fun he => hij (S.labels.injective (Subtype.ext he))

theorem disjoint {i j : ι} (hij : i ≠ j) :
    Disjoint (Ioo (S.x i) (S.x i + S.width i)) (Ioo (S.x j) (S.x j + S.width j)) :=
  disjoint_left.mpr fun _ hz hz' =>
    disjoint_left.mp (S.D.disjoint (S.mem i) (S.mem j) (S.distinct hij))
      ((S.coord_mem _ _).mpr hz) ((S.coord_mem _ _).mpr hz')

theorem disjoint_image (h : IntervalModel 0 1 uniform T) {i j : ι} (hij : i ≠ j) :
    Disjoint (Ioo (S.y i) (S.y i + S.width i)) (Ioo (S.y j) (S.y j + S.width j)) :=
  disjoint_left.mpr fun _ hz hz' =>
    disjoint_left.mp (S.D.imageCell_disjoint h (S.mem i) (S.mem j) (S.distinct hij))
      ((S.coord_image _ _).mpr hz) ((S.coord_image _ _).mpr hz')

theorem translation (i : ι) {z : ℝ} (hz : z ∈ Ioo (S.x i) (S.x i + S.width i)) :
    T^[S.height i] (S.coord z) = S.coord (z + (S.y i - S.x i)) := by
  rw [height, S.D.shift (S.mem i) ((S.coord_mem i z).mpr hz)]
  unfold y x coord
  field_simp [S.pos.ne']
  ring

end Sample
end
end IET.Return
