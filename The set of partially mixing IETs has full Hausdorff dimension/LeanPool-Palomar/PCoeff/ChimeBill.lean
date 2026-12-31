module

public import PCoeff.ChimeCommute

/-! # Paying for collisions between two translated strip codes -/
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


namespace Chime
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}

omit [IsFiniteMeasure μ]

open Wake
variable {w₁ w₂ ρ θ : ℝ}

open Jet PathCost
variable {β : Bool} {o₀ : Fin k} {s₁ b₁ c₁ b₂ c₂ : ℝ}

open Prism RankBand.Harbor RankBand.Harbor.Flint Prism.Hinge.Strand.Gate Traverse.Region Matrix
variable {n₁ : ℕ}

open Windward
variable {n₂ : ℤ} {ε : ℝ}

open Gust Meter
variable {s₂ t₂ t₁ : ℝ} {j₁ : ℤ}


theorem bill (Z : Floor W p x z d P) (hA : Calibrated Z hm K) (hK : 0 ≤ K)
    (hg : 4*|p.jump x i| ≤ x i) (hg' : 0 < |p.jump x i|)
    (hd : 4*|s| ≤ x i) (a t : ℝ)
    (hF : ∀ u ∈ F, u ∈ lanes W P p x i s t (x i/4) 1 ∨
      u+a ∈ lanes W P p x i s t (x i/4) 1) :
    x i*height p z i*volume.real F ≤ 16*K*error W s t*|p.jump x i| := by
  let E := lanes W P p x i s t (x i/4) 1
  have he : volume E ≠ ∞ := measure_ne_top_of_subset inter_subset_left measure_Ico_lt_top.ne
  have he' : volume ((· + a) ⁻¹' E) ≠ ∞ := by rwa [measure_preimage_add_right]
  have h₀ : F ⊆ E ∪ (· + a) ⁻¹' E := fun u hu ↦ hF u hu
  have h₁ := (measureReal_mono h₀ (measure_union_lt_top he.lt_top he'.lt_top).ne).trans
    (measureReal_union_le ..)
  rw [show volume.real ((· + a) ⁻¹' E) = volume.real E by
    rw [measureReal_def,measure_preimage_add_right]; rfl] at h₁
  have h₂ := Gust.relative (s:=s) (N:=1) Z hA hg' hg (by simpa using hd) hK t
  rw [Nat.cast_one] at h₂
  unfold E at h₁
  linarith only [h₂,mul_le_mul_of_nonneg_left h₁ (mul_nonneg (Z.widths i).le (Z.high i).le)]

end Chime
end Riding
end Defect
end PMix.Fixed
