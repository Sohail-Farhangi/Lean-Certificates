module

public import PCoeff.AxisShadow

/-! # Logarithmic normalization with one extra band -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

namespace Strand
open Mosaic Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

variable {R : ℝ}

variable {S : Finset (Fin k)}

open Radial
variable {α : Type*} {F₀ : Filter α} {b₀ u₀ : α → ℝ}


namespace Axis
open Real
variable {η K : ℝ} {m n : ℕ} {a₁ t₁ : ℝ → ℝ}

variable {l r : ℕ × ℕ} {f g : ℝ → ℝ} {U V : ℝ → Prop}

variable {Ω : Type*} [MeasurableSpace Ω] {H : Ω → ℝ} {H₁ H₂ : Ω → ℝ}
    {B₁ B₂ : Ω → Prop} {γ : ℝ → Ω}
variable {J J₁ J₂ G₁ : Ω → Set ℝ}
open Defect.Riding PMix.Zip
variable {Z₁ X₁ : Ω → Fin k → ℝ}

open Plume
variable {P : Plan k}

variable {F : ℝ → Set (Joint k)}


theorem step_plus : Tendsto (fun u ↦ ((steps u:ℝ)+1) / size u)
    (𝓝[>] 0) (𝓝 (1/log 2)) := by
  have ht : Tendsto (fun u ↦ 1 / size u) (𝓝[>] 0) (𝓝 0) := tendsto_const_nhds.div_atTop size_top
  have hh := steps_limit.add ht
  rw [add_zero] at hh
  exact hh.congr fun _ ↦ (add_div ..).symm

theorem recover (P : Plan k) (F : ℝ → Set (Joint k)) (u : ℝ) :
    ((∑ m ∈ Finset.range (steps u+1), bill k (diced P.main F) (point u m) u)/
      ((steps u:ℝ)+1)) * (((steps u:ℝ)+1)/size u) =
    (∑ m ∈ Finset.range (steps u+1), bill k (diced P.main F) (point u m) u) / size u :=
  by rw [← mul_div_assoc,div_mul_cancel₀ _ (by positivity)]

end Axis

end Strand

end Hinge

end Prism
end PMix.Fixed
