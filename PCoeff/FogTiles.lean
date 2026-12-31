module

public import PCoeff.MistRival

/-! # Covering the long coordinate by a grid of the short scale -/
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

open Metric
variable {T D R : ℝ}

abbrev PanelLocal (k : ℕ) := ℝ × (Fin k → ℝ) × (Fin k → ℝ)

def gridPoint (T d : ℝ) (m : ℕ) : PanelLocal k :=
  ((m:ℝ)*d-T,0,0)

theorem grid_near (z : PanelLocal k) (ht : |z.1| ≤ T)
    (hs : ‖z.2‖ ≤ d) (hd : 0 < d) :
    ∃ m ∈ Finset.range (⌊2*T/d⌋₊+1), ‖z-gridPoint T d m‖ ≤ d := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp ht
  let m := ⌊(z.1+T)/d⌋₊
  have hm : (m:ℝ) ≤ (z.1+T)/d := Nat.floor_le (div_nonneg (by linarith) hd.le)
  refine ⟨m,Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor
    (hm.trans (div_le_div_of_nonneg_right (by linarith) hd.le)))),?_⟩
  have hu := (le_div_iff₀ hd).mp hm
  have hl : z.1+T < ((m:ℝ)+1)*d := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)
  rw [Prod.norm_def]
  change max ‖z.1 - ((m:ℝ)*d-T)‖ ‖z.2 - (0,0)‖ ≤ d
  rw [Real.norm_eq_abs,show ((0,0) : (Fin k → ℝ) × (Fin k → ℝ)) = 0 from rfl,sub_zero]
  exact max_le (abs_le.mpr ⟨by linarith,by linarith⟩) hs

end Strand

end Hinge

end Prism
end PMix.Fixed
