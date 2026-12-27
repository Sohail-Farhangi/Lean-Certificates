module
public import Revision.YPPacket

/-! The inverse in the left regular representation gives the transpose relation. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.HaarFrames
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open InnerProductSpace
open Spectral
variable {K : Type} [MetricSpace K] [CompactSpace K] [Group K] [IsTopologicalGroup K]
  [MeasurableSpace K] [BorelSpace K] {ν : Measure K} [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
variable {ι : Type} [Fintype ι] {W : Submodule ℝ (Lp ℝ 2 ν)}
  (b : OrthonormalBasis ι ℝ W)
  (hw : ∀ g x, x ∈ W → (regular ν).A g x ∈ W)
def entry (i j : ι) : C(K,ℝ) :=
  ⟨fun k => ⟪(b j).val, (regular ν).A k⁻¹ (b i).val⟫,
    continuous_const.inner (((regular ν).cont _).comp continuous_inv)⟩

include hw in
theorem apply_entry (i : ι) (k : K) :
    (regular ν).A k⁻¹ (b i).val = ∑ j, entry b i j k • (b j).val := by
  let v : W := ⟨_,hw k⁻¹ _ (b i).property⟩
  have hh := congrArg W.subtype (b.sum_repr' v)
  rw [map_sum] at hh
  simp only [map_smul] at hh
  exact hh.symm

theorem swap_entry (i j : ι) (g : K) : entry b i j g⁻¹ = entry b j i g := by
  change ⟪(b j).val,(regular ν).A g⁻¹⁻¹ (b i).val⟫ =
    ⟪(b i).val,(regular ν).A g⁻¹ (b j).val⟫
  rw [inv_inv,← ((regular ν).A g).inner_map_map (b i).val ((regular ν).A g⁻¹ (b j).val),
    ← (regular ν).mul,mul_inv_cancel,(regular ν).one,real_inner_comm]

end Katznelson.Lifting.HaarFrames
end
