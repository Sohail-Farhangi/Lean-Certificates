module

public import PCoeff.BulkLead
public import PCoeff.BulkWeight

/-! # An unbounded volume ratio is enough to discard a section -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed



namespace Return
open PMix.Rauzy Pressure Matrix Finset Real
open scoped Matrix
variable {k N n m : ℕ} {r p : Rows (Fin k)} {A J l v : List (Arrow (Fin k))}

variable (C : Cut r A J)

open Radial Radial.Upper PMix.SectionMap
variable {x y z : Space k}

open PMix.Tree PMix.Tree.Branches
variable {a δ c : ℝ}

variable (M : Margin r A J a)

open Suspend PMix.Marker
variable (hs : Standard r) (hc : Clean (A++J))

open Tape
variable {ξ ζ : Tape.Path (Gaps r A J)} {s t : ℤ}

open Sector
variable {U V : Set (Space k)}

open Rare
variable {b : ℝ} {w : Block r A J n}

variable (H : Detector r A J) {u ρ κ : ℝ}



include C hs hc M in
theorem excess_of_limit (h : Enlarges H)
    (hl : Tendsto (fun u ↦ bulk H u / scale k u) (𝓝[>] 0) atTop) :
    Secondary C M H := by
  obtain ⟨K,hK,hd⟩ := h
  obtain ⟨c,hc',hm⟩ := charge C M hs hc H
  have hk := inv_pos.mpr hK
  have hp := regular_scale k hk
  let D := K⁻¹^(k-1)/2
  have hD : 0 < D := by unfold D; positivity
  have he := hp.eventually (lt_mem_nhds (half_lt_self (pow_pos hk (k-1))))
  apply tendsto_atTop.mpr
  intro R
  have hj := ((hl.comp (dilate hk)).const_mul_atTop (mul_pos hc' hD)).eventually (eventually_ge_atTop R)
  filter_upwards [unit_small,(dilate hk).eventually hd,(dilate hk).eventually unit_small,he,hj]
    with u hu h₁ h₂ h₃ h₄
  rw [mul_inv_cancel_left₀ hK.ne'] at h₁
  have hn : 0 ≤ bulk H (K⁻¹*u) / scale k (K⁻¹*u) :=
    div_nonneg measureReal_nonneg (scale_pos k h₂).le
  have hD' : D < scale k (K⁻¹*u) / scale k u := h₃
  calc
    R ≤ c*D * (bulk H (K⁻¹*u) / scale k (K⁻¹*u)) := h₄
    _ ≤ c*(scale k (K⁻¹*u) / scale k u) * (bulk H (K⁻¹*u) / scale k (K⁻¹*u)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD'.le hc'.le) hn
    _ = c * bulk H (K⁻¹*u) / scale k u := by
      rw [mul_assoc,mul_comm (_ / _) (_ / _),div_mul_div_cancel₀ (scale_pos k h₂).ne',
        mul_div_assoc]
    _ ≤ _ := div_le_div_of_nonneg_right (hm h₁) (scale_pos k hu).le

end Return
end PMix.Fixed
