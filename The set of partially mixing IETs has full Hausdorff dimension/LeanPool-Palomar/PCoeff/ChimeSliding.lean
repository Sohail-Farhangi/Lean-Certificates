module

public import PCoeff.ChimeIncompatible

/-! # Sliding the observation strip within the column -/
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


theorem sliding (Z : Floor W p x z d P) (hA : Calibrated Z hm K) (hK : 0 ≤ K)
    (hg : 8*|p.jump x i| ≤ x i) (hg' : 0 < |p.jump x i|)
    (hd : 8*|s| ≤ x i) (ha : a ∈ Icc (x i/8) (x i/2)) (t : ℝ) :
    x i*height p z i*volume.real (lanes W P p x i s t a 1) ≤
      16*K*error W s t*|p.jump x i| := by
  obtain ⟨m,h₁,h₂⟩ := Gust.repeats (a:=x i/2) hg' (by linarith only [hg])
  have h := Gust.price Z hA (i:=i) (N:=1) (s:=s) (M₁:=m) (a:=a)
    (by simpa only [Nat.cast_one,one_mul] using (show |s| ≤ a by linarith only [ha.1,hd]))
    (by rw [Nat.cast_one,one_mul]; linarith only [ha.2,h₂,hd,Z.widths i]) hK t
  rw [Nat.cast_one] at h
  linarith only [mul_le_mul_of_nonneg_right h hg'.le,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ (Z.high i).le)
      (measureReal_nonneg (μ:=volume) (s:=lanes W P p x i s t a 1))]

end Chime
end Riding
end Defect
end PMix.Fixed
