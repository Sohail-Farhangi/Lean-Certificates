module

public import PCoeff.ClockTall
public import PCoeff.SourceFloor
public import PCoeff.WidthDistance
public import PCoeff.EdgeScale

/-! # Uniform lower bound for the old physical area -/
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

open PMix.Fixed.Clock
variable {d : ℝ}

open Edge PMix.Fixed.Clock.Score
variable {B u b : ℝ} {f : Space k} {w : Block r A J n}


def toll (A : List (Arrow (Fin k))) (n : ℕ) : ℝ :=
  Speed.length A / (k:ℝ)^n

include C hs

theorem old_area (w : Block r A J n) (hx : Normalized x) (hz : z ∈ source r A) :
    (Speed.length A)⁻¹ * (k:ℝ)^n ≤ height r z ⬝ᵥ (product ℝ (spell w) *ᵥ x) := by
  have : NeZero k := C.ne
  have h₁ : (k:ℝ)^n ≤ tick (spell w) ⬝ᵥ x := by
    simpa only [dotProduct,← mul_sum,hx.2,mul_one] using
      sum_le_sum (s:=Finset.univ) fun i _ ↦
        mul_le_mul_of_nonneg_right (show (k:ℝ)^n ≤ tick (spell w) i from
          by simpa only [List.nil_append] using tick_min C [] w i) (hx.1 i).le
  refine (mul_le_mul_of_nonneg_left h₁ (inv_pos.mpr (Speed.length_pos A)).le).trans ?_
  rw [tick,← dotProduct_mulVec]
  have hw : Widths (spell w) (product ℝ (spell w) *ᵥ x) x := (C.loop w).width_iff.mpr ⟨hx.1,rfl⟩
  simp only [dotProduct,mul_sum,Pi.one_apply,one_mul]
  exact sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (source_floor C hs hz i)
    ((hx.1 i).le.trans (width_mono hw i))

end Return

end PMix.Fixed
