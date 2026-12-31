module

public import PCoeff.AltoFlood
public import PCoeff.AltoWhole

/-! # The first-arrival section has width at least inverse time -/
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


namespace Alto
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}

omit [MeasurableEq X] [IsFiniteMeasure μ]

open Wake
variable {w₁ w₂ ρ θ : ℝ}

open Jet
variable {β : Bool} {o₀ : Fin k} {s₁ b₁ c₁ b₂ c₂ : ℝ}

open PathCost Traverse.Region
variable {n₀ m₀ : ℕ} {c₀ r₁ r₂ : ℝ}

open Meter

open Patrol Matrix
variable {J : List (Arrow (Fin k))}


theorem low [StandardBorelSpace X] [IsProbabilityMeasure μ]
    (Z : Floor W p x z d P) (hc : Calibrated Z hm K) (hk : 0 < K)
    (ht : height p z j ≤ t) (hE : error W s t ≤ 1/4)
    (hG : MeasurableSet G) (hs : G ⊆ Ico 0 (x j))
    (hh : ∀ᵐ q ∂μ, q ∉ miss W s t → W.V.move t q ∉ miss W s t →
      ∃ r ∈ Icc 0 (2*t), ∃ v ∈ G, W.V.move r q = P (L p x j+v) 0) :
    K ≤ 8*t*volume.real G := by
  let N := ⌈(2*t)/height p z j⌉₊+1
  have h₀ : 1 ≤ 2*error W s t + μ.real (flood W (inside P p x z j G) (height p z j) N) := by
    apply Alto.whole
    filter_upwards [hh] with q hq
    intro he he'
    obtain ⟨r,hr,v,hv,heq⟩ := hq he he'
    exact passes Z hr hv heq
  have h₁ := h₀.trans (add_le_add le_rfl (bill W (inside_meas Z hm hG hs) _ N))
  have h₂ := mul_le_mul_of_nonneg_left h₁ hk.le
  rw [mul_add,← mul_assoc K (N:ℝ),mul_comm K (N:ℝ),mul_assoc (N:ℝ) K,area hc hG hs] at h₂
  have h₃ : (N:ℝ)*height p z j ≤ 4*t :=
    (price (Z.high j) (mul_nonneg zero_le_two ((Z.high j).le.trans ht))).trans
      (by linarith only [ht])
  linarith only [h₂,mul_le_mul_of_nonneg_left hE hk.le,
    mul_le_mul_of_nonneg_right h₃ (measureReal_nonneg (μ:=volume) (s:=G))]

end Alto
end Riding
end Defect
end PMix.Fixed
