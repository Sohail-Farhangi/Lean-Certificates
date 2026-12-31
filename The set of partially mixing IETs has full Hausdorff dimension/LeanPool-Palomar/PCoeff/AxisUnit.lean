module

public import PCoeff.AxisLevels
public import PCoeff.StrandScale

/-! # Homogeneity of the primitive table and loss -/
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

open Dock Defect.Riding.Barrier

theorem table_mul (hs : 0 < s) (ht : 0 < t) (p : Rows (Fin k)) (x z : Fin k → ℝ)
    (i : Fin k) (C : List (Fin k)) :
    tableScore p (s • x) (t • z) i C = s*t*tableScore p x z i C := by
  simp only [tableScore,share_mul hs,upstairs ht,downstairs ht,mul_add,Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro j _ <;> ring

theorem loss_mul (hs : 0 < s) (ht : 0 < t) (p : Rows (Fin k)) (x z : Fin k → ℝ)
    (i : Fin k) (C : List (Fin k)) :
    Ports.loss p (s • x) (t • z) i C = s*t*Ports.loss p x z i C := by
  rw [Ports.loss,Ports.loss,area_scale,table_mul hs ht,mul_sub]

end Axis

end Strand

end Hinge

end Prism
end PMix.Fixed
