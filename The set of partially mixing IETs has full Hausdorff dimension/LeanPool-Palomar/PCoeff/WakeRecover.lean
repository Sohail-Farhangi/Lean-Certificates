module

public import PCoeff.WakeWord

/-! # Recovering a primitive column from the error estimate for a positive power -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed









namespace Defect
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
variable {X : Type*} [MeasurableSpace X] [MeasurableEq X] {μ : Measure X} [IsFiniteMeasure μ]
  {W : Axes μ} {k : ℕ} {p : Rows (Fin k)} {x z : Fin k → ℝ} {i j : Fin k}
  {d K M s t a b u v y : ℝ} {P : ℝ → ℝ → X}

open PMix.Fixed.Order
variable {m : Marks p} {g e : ℝ}

open scoped Matrix
variable {f : Fin k → ℝ} {hm : Measurable (Function.uncurry P)}
  {Z : Floor W p x z d P} {q : X} {r : ℝ} {w : List (Fin k)}


variable {r₀ : Rows (Fin k)} {e₀ : Arrow (Fin k)} {A : Set X} {G F : Set ℝ}
  {a₀ b₀ z₀ : Fin k → ℝ} {j₀ i₀ : Fin k} {s₀ : ℝ}

namespace Riding

open Prism.Hinge.Strand PMix.Sectors
variable {H : Motion X} {B C : List (Fin k)} {o : Fin k}

open Prism.Hinge
variable {c : ℝ} {U V : List (Fin k)}

open Absolute.Frame PMix.Window
variable {n m₁ : Fin k}


namespace Wake
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}



open Prism.Shape Traverse.Region Return
variable {M₀ : List (Arrow (Fin k))} {J D n₁ : ℕ}


open Thread Mosaic

theorem recover (hR : Room m x z d g) (hc : Calibrated Z hm (height p z ⬝ᵥ x))
    (ha : 0 < height p z ⬝ᵥ x) (hμ : μ.real Set.univ = 1)
    (hs : Edge.Separated p (height p z)) (h : Walk p M₀ r₀) (hw : Widths M₀ x a₀)
    (hn : 0 < n₁) (hl : |n₁*r₀.jump a₀ l| ≤ d)
    (he : error W (n₁*r₀.jump a₀ l) (n₁*height r₀ (undo M₀ z) l) ≤ u)
    (hcone : z ∈ cone p) (hr : Start p) (ht : Ends r₀ l i) (hz : ∀ j, 0 < height r₀ (undo M₀ z) j)
    (hb : 2*|n₁*r₀.jump a₀ l| < a₀ l) :
    Above p x z (pole M₀ l) (1-u) := by
  obtain ⟨U,hu⟩ := word M₀ l n₁
  have hf : p.jump x ⬝ᵥ ((n₁:ℝ) • pole M₀ l) = n₁*r₀.jump a₀ l := by
    rw [dotProduct_smul,pole_jump h Z.valid hw]; rfl
  have hcost : Edge.cost (height p z) U = n₁*height r₀ (undo M₀ z) l := by
    rw [Edge.cost,hu,dotProduct_smul,pole,transport_area h Z.valid,dotProduct_single,mul_one]
    rfl
  have hp := mul_pos (show (0:ℝ) < n₁ by exact_mod_cast hn) (hz l)
  have hv := exact_value hR hc hl hs hp hcost
  rw [hu,seek_mass W hμ] at hv
  obtain ⟨h₁,h₂⟩ := Strand.reduce h Z.valid hr hw ht hz (power h hn) (by rwa [hf])
  rw [hf] at h₁ h₂
  rw [Above,pole_jump h Z.valid hw]
  refine ⟨fun j ↦ h₁.trans (hl.trans (hR.wide j)),?_⟩
  refine le_trans (b:=Edge.value p x z ((n₁:ℝ) • pole M₀ l) (n₁*r₀.jump a₀ l))
    ?_ (Rank.weight_mono hcone h₂)
  rw [hv,mul_comm (1-u)]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left he _) ha.le

end Wake
end Riding
end Defect
end PMix.Fixed
