module

public import PCoeff.RillBlend
public import PCoeff.RillEqual

/-! # An above-threshold comparison for a signed combination -/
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


namespace Rill
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}



open Prism.Shape Traverse.Region Return
variable {M₀ : List (Arrow (Fin k))} {J D n₁ : ℕ}

variable {v₁ v₂ : Fin k → ℝ} {m₀ : ℕ}


theorem Blend.above (h : Blend m₀ n₁ f v₁ v₂) (hR : Room m x z d g)
    (ha : 0 < height p z ⬝ᵥ x) (hsep : Edge.Separated p (height p z))
    (hf : Above p x z f (1-u)) (hv : Above p x z v₁ (1-v))
    (hs : |p.jump x ⬝ᵥ f| ≤ d) (hs' : |p.jump x ⬝ᵥ v₁| ≤ d)
    (ht : 0 < height p z ⬝ᵥ v₂) (hd : |p.jump x ⬝ᵥ v₂| ≤ d)
    (hu : u < 1) (hv' : v < 1) (hb : m₀*u + n₁*v ≤ b) (hb' : b < 1) :
    Above p x z v₂ (1-b) := by
  obtain ⟨U,hU⟩ := code_of_value
    ((mul_pos (sub_pos.mpr hu) ha).trans_le hf.2)
  obtain ⟨V,hV⟩ := code_of_value
    ((mul_pos (sub_pos.mpr hv') ha).trans_le hv.2)
  let B := Fabric.make hR
  have := B.std
  refine (h.code (coded hU) (coded hV)).above hR B.calibrated ha B.unit hsep hd ht ?_ hb'
  have he := Defect.realize hR B.calibrated ha B.unit hs hf.2
  have he' := Defect.realize hR B.calibrated ha B.unit hs' hv.2
  exact (h.charge _ _ _).trans ((add_le_add
    (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left he' (Nat.cast_nonneg _))).trans hb)

end Rill
end Riding
end Defect
end PMix.Fixed
