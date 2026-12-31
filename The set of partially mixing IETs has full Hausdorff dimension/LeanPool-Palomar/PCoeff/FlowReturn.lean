module

public import PCoeff.FabricFree
public import PCoeff.FlowTime

/-! # A uniform entrance-to-exit time estimate -/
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

variable {f : Fin k → ℝ}


theorem gently (C : Channeled π) : ∀ᶠ u in 𝓝[>] (0:ℝ), Gently C u := by
  have h₀ : Tendsto (fun u : ℝ ↦ u) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have h₁ := (h₀.const_mul (Speed.length C.L))
  have h₂ := h₀.const_mul (Speed.length C.L * (1+Speed.length C.L))
  have h₃ := (h₀.const_mul 2).const_mul (Room.rate k C.eps)
  simp only [mul_zero] at h₁ h₂ h₃
  filter_upwards [unit_small,h₀.eventually (gt_mem_nhds (Room.limit_pos k C.small)),
    h₁.eventually (gt_mem_nhds C.small),h₂.eventually (gt_mem_nhds C.small),
    h₃.eventually (gt_mem_nhds C.small)] with u hu ha hb hc hd
  exact ⟨hu.1.le,hu.2,ha,hb,hc,hd⟩

theorem duration_bound (C : Channeled π)
    {H : Block C.row C.L C.R 1} (hu : Gently C u)
    (hx : x ∈ slice C.R) (hz : z ∈ source C.row C.L)
    (hf : Edge.Separated C.row (height C.row z)) (h : Wins H u x z f) :
    height C.row z ⬝ᵥ f ≤ Room.rate k C.eps * (2*u) * boost H z := by
  let A : Spot C := ⟨widthMap H x,z,(width_apply C.cut H hx).1,hz⟩
  let B : Spot C := ⟨x,act C.row (spell H) z,hx,(reverse_range C.cut C.standard H hz).1⟩
  have hs : A.Step B H := ⟨rfl,rfl⟩
  have hB : B.free := hs.route.free.mp hf
  have ht := hs.forward (A.realizes hu h.2)
  have hb := zero_lt_one.trans_le (boost_one C.cut C.standard hz H)
  apply (div_le_iff₀ hb).mp
  apply B.short_time hB hu ht
  change height C.row z ⬝ᵥ f / boost H z <
    row C.row ((boost H z)⁻¹ • undo (spell H) z) C.label.a
  rw [map_smul,Pi.smul_apply,smul_eq_mul,div_eq_inv_mul]
  exact mul_lt_mul_of_pos_left (h.1 z hz _) (inv_pos.mpr hb)

end Spot
end Peak.Channeled
end PMix.Fixed
