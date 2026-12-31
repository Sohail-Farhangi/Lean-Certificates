module

public import PCoeff.ChimeSliding
public import PCoeff.ChimeAdjust

/-! # Cost of losing an exact return segment after the reduced shift -/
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


theorem change (Z : Floor W p x z d P) (hA : Calibrated Z hm K) (hK : 0 ≤ K)
    (hg : 8*|p.jump x i| ≤ x i) (hg' : 0 < |p.jump x i|)
    (hd : 8*|s| ≤ x i) (he : s₂ = s+j₁*p.jump x i) (he' : |s₂| ≤ |p.jump x i|)
    (ha : a ∈ Icc (x i/8) (x i/2)) (hb : a+b ∈ Icc (x i/8) (x i/2))
    (hF : F ⊆ Ico a (a+|p.jump x i|)) (t : ℝ)
    (h : ∀ u ∈ F, Echo W P p x i b r u ∧ ¬ Echo W P p x i b r (u+s₂)) :
    x i*height p z i*volume.real F ≤ 32*K*error W s t*|p.jump x i| := by
  let E := lanes W P p x i s t a 1
  let D := lanes W P p x i s t (a+b) 1
  have hs : F ⊆ E ∪ (· + b) ⁻¹' D := by
    intro u hu
    by_contra hv
    have hv' : u ∉ E ∧ u+b ∉ D := not_or.mp hv
    have hu' : u+b ∈ Ico (a+b) (a+b+|p.jump x i|) := by
      constructor <;> linarith only [(hF hu).1,(hF hu).2]
    have h₁ := adjusted Z hg hd ha (hF hu) hv'.1 he he'
    have h₂ := adjusted Z hg hd hb hu' hv'.2 he he'
    apply (h u hu).2
    unfold Echo
    rw [show u+s₂+b = u+b+s₂ by ring]
    exact h₁.transfer h₂ (h u hu).1
  have h₀ : volume E ≠ ∞ := measure_ne_top_of_subset inter_subset_left measure_Ico_lt_top.ne
  have h₁ : volume D ≠ ∞ := measure_ne_top_of_subset inter_subset_left measure_Ico_lt_top.ne
  have h₂ : volume ((· + b) ⁻¹' D) ≠ ∞ := by rwa [measure_preimage_add_right]
  have h₃ := (measureReal_mono hs (measure_union_lt_top h₀.lt_top h₂.lt_top).ne).trans
    (measureReal_union_le ..)
  rw [show volume.real ((· + b) ⁻¹' D) = volume.real D by
    rw [measureReal_def,measure_preimage_add_right]; rfl] at h₃
  unfold E D at h₃
  linarith only [sliding Z hA hK hg hg' hd ha t,sliding Z hA hK hg hg' hd hb t,
    mul_le_mul_of_nonneg_left h₃ (mul_nonneg (Z.widths i).le (Z.high i).le)]

end Chime
end Riding
end Defect
end PMix.Fixed
