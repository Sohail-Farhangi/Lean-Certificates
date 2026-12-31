module

public import PCoeff.GuardUpper
public import PCoeff.ThinToll

/-! # Reducing all upper tests to top-exponent ambiguity and the word guard -/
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


variable {X : Type} (W : ℝ → Window (Gaps r A J) X)

theorem from_thin (h : (gauge C M).Thin W) :
    ∀ᶠ σ in 𝓝[>] (0:ℝ), ∃ H : Margin r A J (k-σ), Boundary C H W := by
  filter_upwards [C.margins,(gauge C M).thin_toll h] with σ hσ hu
  exact ⟨hσ,h.1,hu⟩

theorem covered (h : (gauge C M).Thin W) (hs : Standard r)
    {R : Orders k} (hR : presents R r) (hg : Guarded W) :
    ∀ᶠ σ in 𝓝[>] (0:ℝ), ∃ H : Margin r A J (k-σ), ∃ B : Boundary C H W,
      (sectionOf C H W B).Cover R := by
  filter_upwards [from_thin C M W h] with σ hσ
  obtain ⟨H,B⟩ := hσ
  exact ⟨H,B,guard_upper C H W B hs hR hg⟩

end Return

end PMix.Fixed
