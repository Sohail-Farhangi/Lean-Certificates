module

public import PCoeff.MeshAverage
public import PCoeff.MeshCrop

/-! # Adding the last partial scale does not change the logarithmic coefficient -/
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


variable {f : ℝ → ℝ → ℝ}

theorem PerBand.last (hf : PerBand f c) :
    Tendsto (fun u ↦ f (point u (steps u)) u / size u) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨K,_,hK⟩ := hf.bound
  have hh : Tendsto (fun u ↦ (K+|c|) / size u) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atTop size_top
  refine Metric.tendsto_nhds.mpr fun ε he ↦ ?_
  filter_upwards [unit_small,hh.eventually (gt_mem_nhds he)] with u hu ht
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos (steps_pos hu)]
  have ht' := hK (point u (steps u)) u (mul_pos hu.1 (by positivity)) hu.1
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right
    (by simpa using (abs_add_le (f (point u (steps u)) u - c) c).trans (add_le_add_left ht' |c|)) (steps_pos hu).le) ht

theorem PerBand.enlarged (hf : PerBand f c) :
    Tendsto (fun u ↦ (∑ j ∈ Finset.range (steps u+1), f (point u j) u) / size u)
      (𝓝[>] 0) (𝓝 (c / Real.log 2)) := by
  have hh := hf.factor.add hf.last
  rw [add_zero] at hh
  exact hh.congr fun u ↦ by rw [Finset.sum_range_succ,add_div]; rfl

end Strand

end Hinge

end Prism
end PMix.Fixed
