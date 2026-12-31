module

public import PCoeff.AxisLinear
public import PCoeff.PrincipalLocate

/-! # Height, flag, and area functions on a slice -/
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


theorem Forms.left (hz : Forms K η γ Z₁) (p : Rows (Fin k)) (i : Fin k) :
    Form K η γ (fun b ↦ L p (Z₁ b) i) := hz.linear (readFlag p.top i)

theorem Forms.right (hz : Forms K η γ Z₁) (p : Rows (Fin k)) (i : Fin k) :
    Form K η γ (fun b ↦ PMix.Zip.R p (Z₁ b) i) := hz.linear (readFlag p.bottom i)

theorem Forms.high (hz : Forms K η γ Z₁) (p : Rows (Fin k)) :
    Forms K η γ (fun b ↦ height p (Z₁ b)) :=
  fun i ↦ hz.linear ((LinearMap.proj i).comp (row p))

theorem Forms.dot (hz : Forms K η γ Z₁) (hx : Forms K η γ X₁) :
    Form K η γ (fun b ↦ Z₁ b ⬝ᵥ X₁ b) :=
  form_sum (D:=fun i b ↦ Z₁ b i * X₁ b i) _ fun i _ ↦ (hz i).mul (hx i)

theorem Forms.charge (hz : Forms K η γ Z₁) (U : List (Fin k)) :
    Form K η γ (fun b ↦ Edge.cost (Z₁ b) U) :=
  hz.dot (X₁:=fun _ ↦ vector U) (fun _ ↦ scalar ..)

end Axis

end Strand

end Hinge

end Prism
end PMix.Fixed
