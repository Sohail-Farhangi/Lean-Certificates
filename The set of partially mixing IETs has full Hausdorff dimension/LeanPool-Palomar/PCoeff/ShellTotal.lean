module

public import PCoeff.ShellInner
public import PCoeff.ShellProduct
public import PCoeff.ShellPair

/-! # Exact mass of a lifted event with no product-set restriction -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Shell
open Radial Sector MeasureTheory.Measure Module
open scoped Matrix Classical
variable {k : ℕ} {s t : ℝ} {x y : Space k}
  {G F : Set (Space k × Space k)} {P Q : Space k × Space k → ℝ}
  {L M : Space k →ₗ[ℝ] ℝ} {H : Space k →ₗ[ℝ] Space k}
  {U V X Y : Set (Space k)} {m : ℝ}


theorem area_formula (P : Patch L X) (Q : Patch M Y) (h : Positive X Y H m)
    (hk : k ≠ 0) (hg : MeasurableSet G) :
    volume (over L M H X Y G) = factor k * joint L M H X Y G := by
  rw [product P.meas Q.meas hg,integrated Q hg,← separate P hk (show_price Q hg)]
  apply setLIntegral_congr_fun (cut_meas L P.meas _)
  intro x hx
  exact vertical Q h hk hg hx

end Shell
end PMix.Fixed
