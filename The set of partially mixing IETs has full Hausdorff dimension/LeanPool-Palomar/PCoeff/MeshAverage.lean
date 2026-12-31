module

public import PCoeff.MeshCentral
public import PCoeff.MeshEdge

/-! # Asymptotic mass of a triangular array of scale windows -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

namespace Strand
open Mosaic Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

variable {R : ℝ}

variable {S : Finset (Fin k)}

open Radial
variable {α : Type*} {F₀ : Filter α} {b₀ u₀ : α → ℝ}


theorem steps_top : Tendsto steps (𝓝[>] 0) atTop := by
  unfold steps
  refine tendsto_nat_floor_atTop.comp ?_
  simpa only [div_eq_mul_inv] using size_top.atTop_mul_const
    (inv_pos.mpr (Real.log_pos (by norm_num : (1:ℝ) < 2)))

def ladder (f : ℝ → ℝ → ℝ) (u : ℝ) :=
  ∑ j ∈ Finset.range (steps u), f (point u j) u

variable {f : ℝ → ℝ → ℝ}

theorem PerBand.average (hf : PerBand f c) :
    Tendsto (fun u ↦ ladder f u / (steps u:ℝ)) (𝓝[>] 0) (𝓝 c) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨K,_,hK⟩ := hf.bound
  obtain ⟨N,hN⟩ := hf.central (half_pos hε)
  have hl : Tendsto (fun u ↦ 2*N*K / (steps u:ℝ)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp steps_top)
  filter_upwards [unit_small,steps_top.eventually (eventually_ge_atTop (N+N)),
    steps_top.eventually (eventually_gt_atTop 0),hl.eventually (gt_mem_nhds (half_pos hε))]
      with u hu hn hp ht
  have hi : 0 < (steps u:ℝ) := by exact_mod_cast hp
  rw [div_lt_iff₀ hi] at ht
  have hh := range_edge (fun j ↦ f (point u j) u - c) (half_pos hε) hn
    (fun j _ ↦ hK _ _ (mul_pos hu.1 (by positivity)) hu.1)
    (fun j _ ↦ hN _ hu j)
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hh
  have he : ladder f u / (steps u:ℝ) - c = (ladder f u - (steps u:ℝ)*c)/(steps u:ℝ) := by
    field_simp
  rw [Real.dist_eq,he,abs_div,abs_of_pos hi,div_lt_iff₀ hi]
  unfold ladder
  exact hh.trans_lt (by linarith only [ht])

theorem PerBand.factor (hf : PerBand f c) :
    Tendsto (fun u ↦ ladder f u / size u) (𝓝[>] 0) (𝓝 (c / Real.log 2)) := by
  have hh := hf.average.mul steps_limit
  rw [← mul_div_assoc,mul_one] at hh
  refine hh.congr' ?_
  filter_upwards [steps_top.eventually (eventually_gt_atTop 0)] with u hu
  have hn : (steps u:ℝ) ≠ 0 := by positivity
  rw [← mul_div_assoc,div_mul_cancel₀ _ hn]

end Strand

end Hinge

end Prism
end PMix.Fixed
