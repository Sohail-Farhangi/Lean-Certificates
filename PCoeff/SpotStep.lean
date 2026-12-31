module

public import PCoeff.SpotDetect
public import PCoeff.FabricMeasure

/-! # The two coordinate scales of a single split transition -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

variable {k : ℕ} {u v : ℝ} {g : Bool} {π : Equiv.Perm (Fin k)}
namespace Peak.Channeled
open PMix.Rauzy Return Defect Suspend Fabric
open scoped Matrix
variable {C : Channeled π} {x z : Fin k → ℝ} {s t : ℝ}

namespace Spot
variable {X Y : Spot C} {H : Block C.row C.L C.R 1}


open PMix.SectionMap

def Step (X Y : Spot C) (H : Block C.row C.L C.R 1) :=
  X.w = widthMap H Y.w ∧ Y.z = act C.row (spell H) X.z

theorem step_growth (X : Spot C) (H : Block C.row C.L C.R 1) :
    k ≤ boost H X.z := by
  have hx := source_base C.cut C.standard X.rear
  have ht := gain_after (C.cut.right.append (H 0).property.1) C.cut.left C.standard.1
    C.cut.lp hx.1
  rw [hx.2,mul_one] at ht
  simpa [boost,spell,List.ofFn_succ,Rauzy.expand,Rauzy.segment] using ht

theorem Step.route (h : X.Step Y H) :
    Route X.sheet Y.sheet (den H Y.w)⁻¹ (boost H X.z) := by
  have h₁ : 0 < den H Y.w := mass_pos (C.cut.loop H).positiveColumns.col Y.front.2
  have h₂ := zero_lt_one.trans_le (boost_one C.cut C.standard X.rear H)
  refine ⟨inv_pos.mpr h₁,h₂,spell H,C.cut.loop H,?_,?_⟩
  · change Widths (spell H) X.w ((den H Y.w)⁻¹ • Y.w)
    rw [(C.cut.loop H).width_iff,Matrix.mulVec_smul,width_map C.cut H Y.front.2,
      inv_smul_smul₀ h₁.ne',h.1]
    exact ⟨fun i ↦ mul_pos (inv_pos.mpr h₁) ((slice_normal C.cut Y.front).1 i),rfl⟩
  change X.z = product ℝ (spell H) *ᵥ (boost H X.z • Y.z)
  rw [h.2]
  change X.z = product ℝ (spell H) *ᵥ
    (boost H X.z • ((boost H X.z)⁻¹ • undo (spell H) X.z))
  rw [smul_inv_smul₀ h₂.ne',cancel (C.cut.loop H)]

end Spot

end Peak.Channeled

end PMix.Fixed
