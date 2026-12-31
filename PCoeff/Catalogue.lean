module

public import PCoeff.Pencil
public import PCoeff.ReCut
public import PCoeff.ThinUpper

/-! # A geometric catalogue of the possible ambiguous pencils -/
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

open Radial.Band
variable {i j : Fin k} {t : ℝ}

open Pressure.Gauge
variable {H : Matrix (Fin k) (Fin k) ℝ}

variable {X : Type} (W : ℝ → Window (Gaps r A J) X) {b B t' : ℝ} {j₀ : ℕ}


def Catalogue :=
  ∃ B b : ℝ, 0 < B ∧ 0 < b ∧ ∃ j₀ : ℕ, ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ j ≥ j₀,
    ∀ c : Block r A J 1, ∃ t L : ℝ, 0 < t ∧
      L*t ≤ B*exp (B*roof 1 c-b*j) ∧
      Listable (m:=j) (n:=j) (recut ((W u).bad j)) c t L

theorem speed_choice (hB : 0 < B) (hb : 0 < b) (j₀ : ℕ) (hc : 0 < c) :
    ∃ d : ℝ, 0 < d ∧ B*d ≤ b/2 ∧ d*j₀ ≤ c := by
  let d := min (b/2/B) (c/((j₀:ℝ)+1))
  have hd : 0 < d := by unfold d; positivity
  refine ⟨d,hd,(le_div_iff₀' hB).mp (min_le_left _ _),?_⟩
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hd.le).trans
    ((le_div_iff₀ (by positivity : 0 < (j₀:ℝ)+1)).mp (min_le_right _ _))

end Return

end PMix.Fixed
