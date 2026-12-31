module

public import PCoeff.FogTube
public import PCoeff.FogExponent

/-! # Uniform volume bound for the inverse image of a thin box -/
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


variable {T : ℝ}

def tube (F : (Fin k → ℝ) →ₗ[ℝ] PanelLocal k) (T d : ℝ) :=
  {z | |(F z).1| ≤ T ∧ ‖(F z).2‖ ≤ d}

theorem tube_bound (hk : 1 ≤ k) {F : (Fin k → ℝ) →ₗ[ℝ] PanelLocal k}
    (hf : Function.Injective F) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ d T : ℝ, 0 < d → d ≤ T →
      volume (tube F T d) ≤ ENNReal.ofReal (K*T*d^(k-1)) := by
  obtain ⟨L,hl⟩ := F.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  let f := LinearMap.toContinuousLinearMap L
  refine ⟨3*(2*‖f‖)^k,by positivity,?_⟩
  intro d T hd ht
  have hs : tube F T d ⊆ coverTube f T d := by
    intro z hz
    have he : f (F z) = z := LinearMap.congr_fun hl z
    exact he ▸ tube_mem f (Z:=F z) hz.1 hz.2 hd
  exact (measure_mono hs).trans ((tube_vol f hd (hd.le.trans ht)).trans
    (ENNReal.ofReal_le_ofReal (short_power hk hd ht (norm_nonneg f))))

end Strand

end Hinge

end Prism
end PMix.Fixed
