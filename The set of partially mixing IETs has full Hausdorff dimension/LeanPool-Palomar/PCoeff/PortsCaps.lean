module

public import PCoeff.PortsAlpha

/-! # Uniform volume bounds for the two allowed height sets -/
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

omit [MeasurableEq X] [IsFiniteMeasure μ]

namespace Ports
open Prism
variable {l h : Fin k}

open Barrier
variable {ε : ℝ}


def high (p : Rows (Fin k)) (z : Fin k → ℝ) (i j : Fin k) (C : List (Fin k)) :=
  volume.real (upperSet p z i j C)

def low (p : Rows (Fin k)) (z : Fin k → ℝ) (i j : Fin k) (C : List (Fin k)) :=
  volume.real (lowerSet p z i j C)

theorem clip (h : G ⊆ Ico a b) (hh : a ≤ b) :
    volume.real G ≤ b-a := by
  have he := measureReal_mono (μ:=volume) h (by simp)
  rwa [Real.volume_real_Ico,max_eq_left (sub_nonneg.mpr hh)] at he

theorem high_le (ha : 0 ≤ a) (hh : ∀ y ∈ upperSet p z i j C, y < a) :
    high p z i j C ≤ a := by
  simpa only [high,sub_zero] using clip (G:=upperSet p z i j C)
    (fun y hy ↦ ⟨hy.1.1,hh y hy⟩) ha

theorem low_le (ha : 0 ≤ a) (hh : ∀ y ∈ lowerSet p z i j C, -a ≤ y) :
    low p z i j C ≤ a := by
  simpa only [low,zero_sub,neg_neg] using clip (G:=lowerSet p z i j C)
    (fun y hy ↦ ⟨hh y hy,hy.1.2⟩) (neg_nonpos.mpr ha)

theorem high_cap (hz : z ∈ cone p) (j : Fin k) :
    high p z i j C ≤ L p z i :=
  high_le (hz.1 i) (fun _ h ↦ h.1.2)

theorem low_cap (hz : z ∈ cone p) (i j : Fin k) :
    low p z i j C ≤ -R p z j :=
  low_le (hz.2 j) (fun _ h ↦ (neg_neg _).le.trans h.1.1)

end Ports

end Riding

end Defect

end PMix.Fixed
