module

public import PCoeff.ProductPivot
public import PCoeff.Catalogue

/-! # Selecting the large coordinate uniformly for each integer matrix -/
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


variable {u : ℝ}

theorem pick (hs : Standard r) (h : Walk r l r)
    (hB : 0 ≤ B) (hi : ∀ x, ‖(product ℝ l)⁻¹ *ᵥ x‖ ≤ B * ‖x‖)
    (hu : 0 < u) (hu' : u ≤ 1/2) :
    ∃ f : Matrix (Fin k) (Fin k) ℤ → Pencil k, ∀ F,
      (f F).mat = defect r u F * product ℝ l ∧
      u ≤ k * (|(f F).mat (f F).row (f F).col| * B) := by
  suffices ∀ F, ∃ P : Pencil k, P.mat = defect r u F * product ℝ l ∧
      u ≤ k * (|P.mat P.row P.col| * B) by
    choose f hf hg using this
    exact ⟨f,fun F ↦ ⟨hf F,hg F⟩⟩
  intro F
  obtain ⟨i,j,hj⟩ := product_pivot hs h hB hi hu' F
  have hh : (defect r u F * product ℝ l) i j ≠ 0 := by
    intro he
    rw [he,abs_zero,zero_mul,mul_zero] at hj
    exact hu.not_ge hj
  exact ⟨⟨_,i,j,hh⟩,rfl,hj⟩

end Return

end PMix.Fixed
