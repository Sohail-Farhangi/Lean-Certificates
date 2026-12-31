module

public import PCoeff.AxisForm

/-! # Sums and arbitrary fixed linear functionals -/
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

theorem form_sum {ι : Type*} {D : ι → Ω → ℝ} (T : Finset ι)
    (h : ∀ i ∈ T, Form K η γ (D i)) :
    Form K η γ (fun x ↦ ∑ i ∈ T, D i x) :=
  ⟨Finset.measurable_fun_sum T (fun i hi ↦ (h i hi).meas),
    Axis.sum (f:=fun i u ↦ D i (γ u)) T (fun i hi ↦ (h i hi).poly)⟩

def Forms (K η : ℝ) (γ : ℝ → Ω) (Y₁ : Ω → Fin k → ℝ) :=
  ∀ i, Form K η γ (fun b ↦ Y₁ b i)

variable {Y₁ : Ω → Fin k → ℝ}

theorem Forms.linear (h : Forms K η γ Y₁) (D : (Fin k → ℝ) →ₗ[ℝ] ℝ) :
    Form K η γ (fun b ↦ D (Y₁ b)) := by
  have he (b : Ω) : D (Y₁ b) = ∑ i, Y₁ b i * D (Pi.single i 1) := by
    have hs : ∑ i, Y₁ b i • (Pi.single i (1:ℝ) : Fin k → ℝ) = Y₁ b := by
      ext j
      simp [Finset.sum_apply,Pi.single_apply]
    conv_lhs => rw [← hs,map_sum]
    simp only [map_smul,smul_eq_mul]
  simp_rw [he]
  exact form_sum (D:=fun i b ↦ Y₁ b i * D (Pi.single i 1)) _ fun i _ ↦
    (h i).mul (scalar ..)

end Axis

end Strand

end Hinge

end Prism
end PMix.Fixed
