module

public import PCoeff.MeshLimits
public import PCoeff.HingeLog

/-! # Averaging cost over geometrically many scales -/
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


open Real
def steps (u : ℝ) := ⌊size u / log 2⌋₊

theorem steps_pos (hu : u ∈ Ioo (0:ℝ) 1) : 0 < size u :=
  log_pos ((one_lt_div hu.1).mpr hu.2)

theorem steps_log (hu : u ∈ Ioo (0:ℝ) 1) :
    (steps u : ℝ) ≤ size u / log 2 ∧ size u / log 2 < (steps u : ℝ) + 1 :=
  ⟨Nat.floor_le (div_pos (steps_pos hu) (log_pos (by norm_num))).le,Nat.lt_floor_add_one _⟩

theorem span_last (hu : u ∈ Ioo (0:ℝ) 1) :
    point u (steps u) ≤ 1 ∧ 1 < 2 * point u (steps u) := by
  have ht := log_pos (by norm_num : (1:ℝ) < 2)
  have hs := steps_log hu
  have ha := (le_div_iff₀ ht).mp hs.1
  have hb := (div_lt_iff₀ ht).mp hs.2
  rw [size,one_div,log_inv] at ha hb
  have hp : 0 < point u (steps u) := mul_pos hu.1 (by positivity)
  have he : log (point u (steps u)) = log u + steps u * log 2 := by
    rw [point,log_mul hu.1.ne' (by positivity),log_pow]
  rw [← log_le_log_iff hp zero_lt_one,← log_lt_log_iff zero_lt_one (by positivity),
    log_one,log_mul (by norm_num : (2:ℝ) ≠ 0) hp.ne',he]
  constructor <;> linarith

theorem steps_limit : Tendsto (fun u ↦ (steps u : ℝ)/size u) (𝓝[>] 0) (𝓝 (1/log 2)) := by
  have hh : Tendsto (fun u ↦ 1/log 2 - (size u)⁻¹) (𝓝[>] 0) (𝓝 (1/log 2)) := by
    simpa using (tendsto_const_nhds (x:=1/log 2) |>.sub size_top.inv_tendsto_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hh tendsto_const_nhds ?_ ?_
  · filter_upwards [unit_small] with u hu
    have ht := steps_pos hu
    rw [le_div_iff₀ ht,sub_mul,inv_mul_cancel₀ ht.ne',div_mul_eq_mul_div,one_mul]
    linarith [(steps_log hu).2]
  filter_upwards [unit_small] with u hu
  rw [div_le_iff₀ (steps_pos hu),div_mul_eq_mul_div,one_mul]
  exact (steps_log hu).1

end Strand

end Hinge

end Prism
end PMix.Fixed
