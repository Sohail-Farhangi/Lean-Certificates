module

public import PCoeff.AreaLip
public import PCoeff.ProbabilityGap
public import PCoeff.IntegratedGap

/-! # A uniform summable distortion for a fixed future block -/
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


def blur (C : Cut r A J) (M : Margin r A J a) (n : ℕ) :=
  let F := forwardPlane C M
  k*(F.D * exp (-F.a*n))/(((Speed.length A)⁻¹)^k*((Speed.length A)⁻¹)^k)

theorem blur_nonneg (n : ℕ) : 0 ≤ blur C M n := by
  have h := (forwardPlane C M).bound
  have hp := (C.pos_inv A).1
  unfold blur
  dsimp only
  positivity

theorem blur_decay : Tendsto (blur C M) atTop (𝓝 0) := by
  let F := forwardPlane C M
  have he := ((exp_decay F.D F.positive).const_mul (k:ℝ)).div_const
    (((Speed.length A)⁻¹)^k*((Speed.length A)⁻¹)^k)
  rw [mul_zero,zero_div] at he
  exact he

include C hs in
theorem inlet_int (hx : x ∈ slice J) :
    Integrable (Sector.weight (row r) x) (inletLaw r A) := by
  let _ : IsFiniteMeasure (inletLaw r A) := (inlet_patch C hs).small
  have hm : Measurable (Sector.weight (row r) x) :=
    ((east (row r) x).continuous_of_finiteDimensional.measurable.pow_const k).inv
  apply Integrable.of_bound hm.aestronglyMeasurable ((((Speed.length A)⁻¹)^k)⁻¹)
  filter_upwards [rays_ae _ (inlet_patch C hs).meas] with y hy
  have he := weight_bound (C.pos_inv A).1 ((return_positive C hs).bound _ hx _ hy)
  rw [Real.norm_of_nonneg he.1.le]
  exact he.2

include hs in
theorem inlet_gap (hx : x ∈ tile w) (hz : z ∈ tile w) :
    ∀ᵐ y ∂inletLaw r A, |Sector.weight (row r) x y-Sector.weight (row r) z y| ≤ blur C M n := by
  filter_upwards [rays_ae _ (inlet_patch C hs).meas] with y hy
  have hf := inlet_source hy
  exact kernel_gap (C.pos_inv A).1 (area_range C hs hx.2 hf) (area_range C hs hz.2 hf) k
    ((area_lip (source_base C hs hf) x z).trans ((forwardPlane C M).diameter w _ hx _ hz))

end Return

end PMix.Fixed
