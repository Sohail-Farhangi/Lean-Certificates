module

public import PCoeff.MeshSteps
public import PCoeff.MeshBill

/-! # Uniform convergence away from the two ends -/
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


variable {f : ℝ → ℝ → ℝ} {ε : ℝ}

theorem PerBand.close (hf : PerBand f c) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a u, 0 < a → 0 < u → a ≤ δ → u/a ≤ δ → |f a u - c| ≤ ε := by
  by_contra! h
  let g (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)
  have ht : Tendsto g atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose a u ha hu hb hd he using fun n ↦ h (g n) (by unfold g; positivity)
  have hh : Corner atTop a u := ⟨ha,hu,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun n ↦ (ha n).le) hb,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun n ↦ (div_pos (hu n) (ha n)).le) hd⟩
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp (hf.along a u hh) ε hε).exists
  rw [Real.dist_eq] at hn
  exact (he n).not_ge hn.le

theorem PerBand.central (hf : PerBand f c) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ u ∈ Ioo (0:ℝ) 1, ∀ j : ℕ, N ≤ j → j+N ≤ steps u →
      |f (point u j) u - c| ≤ ε := by
  obtain ⟨δ,hδ,ht⟩ := hf.close hε
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (1/δ) (show (1:ℝ) < 2 by norm_num)
  rw [div_lt_iff₀ hδ,mul_comm] at hN
  refine ⟨N,fun u hu j hj hn ↦ ?_⟩
  have hp : 0 < point u j := mul_pos hu.1 (by positivity)
  refine ht _ _ hp hu.1 ?_ ?_
  · apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2^N by positivity)
    rw [point,mul_assoc,← pow_add]
    exact ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hn)
      hu.1.le).trans (span_last hu).1).trans hN.le
  rw [div_le_iff₀ hp,point,mul_left_comm]
  exact le_mul_of_one_le_right hu.1.le (hN.le.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num) hj) hδ.le))

end Strand

end Hinge

end Prism
end PMix.Fixed
