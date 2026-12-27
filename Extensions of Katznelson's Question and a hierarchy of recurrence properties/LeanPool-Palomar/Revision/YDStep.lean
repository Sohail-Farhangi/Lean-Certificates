module
public import Revision.YDAmple
public import Revision.YDSelect

/-! Compact extension step of bounded-dilation multiple recurrence. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.FinitePattern
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open Polynomial
open Reduction
open scoped ENNReal
variable {K : Type} [MetricSpace K] [CompactSpace K] [Group K] [IsTopologicalGroup K]
  [MeasurableSpace K] [BorelSpace K] {ν : Measure K} [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
variable {Z Y : Process} (a : Raw Z K) (p : RawCover a ν Y)

include p in
theorem step (ih : Strong Z) : Strong Y := by
  classical
  intro A ha F hf h0
  obtain ⟨B,hb,V,hv,hm,η,he,hw⟩ := ample a p ha hf
  obtain ⟨ι,_,c,hc⟩ := palette hv
  obtain ⟨D,N,hd,hn,hd0,hn0,hh⟩ := dilation F hf ι
  let _ : Fintype ↥D := hd.fintype
  let _ : Fintype ↥N := hn.fintype
  obtain ⟨L,δ,hδ,h⟩ := ih B hb D hd hd0
  refine ⟨hn.toFinset.sup id * L,η * (δ / ((Fintype.card (↥D × ↥N):ℝ≥0∞)+1)),
    pos_iff_ne_zero.mpr (mul_ne_zero he.ne' (ENNReal.div_pos hδ.ne' (by finiteness)).ne'),fun n => ?_⟩
  obtain ⟨k,hk,hl,hk'⟩ := h n
  obtain ⟨j,hj,hg⟩ := select a c hc hb.1 hf hm h0 hh hδ hk'
  refine ⟨j*k,Nat.mul_pos (hn0 j hj) hk,Nat.mul_le_mul
    (Finset.le_sup (f:=id) (hn.mem_toFinset.mpr hj)) hl,?_⟩
  rw [Nat.cast_mul,mul_assoc]
  exact (mul_le_mul_right hg η).trans (hw _)


end Katznelson.Lifting.Averaging.FinitePattern
end
