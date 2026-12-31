module

public import PCoeff.IntegralBand
public import PCoeff.CatalogueThin

/-! # From integer defect representations to a pressure boundary -/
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

open Radial.Band
variable {i j : Fin k} {t : ℝ}

open Pressure.Gauge
variable {H : Matrix (Fin k) (Fin k) ℝ}

variable {X : Type} (W : ℝ → Window (Gaps r A J) X) {b B t' : ℝ} {j₀ : ℕ}

variable {D u β R h : ℝ}


include C M hs in
theorem list_of_integral (h : IntegralBand W) : Catalogue W := by
  obtain ⟨D,β,hD,hβ,j₀,h⟩ := h
  obtain ⟨L,hL,hl⟩ := C.inverse M hs
  let B := max D ((k:ℝ)*L)
  have hB : 1 ≤ B := hD.trans (le_max_left _ _)

  have hp := zero_lt_one.trans_le hB
  refine ⟨enlarged B (k*k),β,enlarged_pos hp _,hβ,j₀,?_⟩
  filter_upwards [h,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with u hu hu₁ hu₂ j hj c
  have hu' : u ∈ Set.Ioc (0:ℝ) (1/2) := ⟨hu₁,le_of_lt hu₂⟩
  have hr : 0 ≤ roof 1 c := (mul_nonneg (Nat.cast_nonneg _) C.log_pos.le).trans (C.linear c)
  have hR := budget_one hB hr
  have hR' := zero_lt_one.trans_le hR
  refine ⟨_,_,mul_pos hR' (exp_pos (-(β*j))),absorb_count hp hr (k*k) (β*j),?_⟩
  refine exact_list C hs hu' hR (mul_pos hL (exp_pos _)).le (budget_inv hB (le_max_right _ _) hr)
    c (hl _ c) _ ?_
  exact fun w v hw ↦ exact_grow (hu j hj c w v hw) hu'.1
    (budget_mono (zero_le_one.trans hD) (le_max_left _ _) hr)

end Return

end PMix.Fixed
