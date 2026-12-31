module

public import PCoeff.AxisQuantify
public import PCoeff.AxisFlags

/-! # Strict tests for the interior of a finite cone -/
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


def strict (D : (Fin k → ℝ) →ₗ[ℝ] ℝ) (z : Fin k → ℝ) := D = 0 ∨ 0 < D z

theorem strict_iff (D : (Fin k → ℝ) →ₗ[ℝ] ℝ) (z : Fin k → ℝ) :
    strict D z ↔ ∀ᶠ y in 𝓝 z, 0 ≤ D y := by
  constructor
  · rintro (rfl|h)
    · exact Eventually.of_forall fun _ ↦ le_rfl
    exact ((D.continuous_of_finiteDimensional.tendsto z).eventually
      (lt_mem_nhds h)).mono fun _ he ↦ he.le
  intro h
  by_cases hh : 0 < D z
  · exact Or.inr hh
  have hz : D z = 0 := le_antisymm (not_lt.mp hh) h.self_of_nhds
  left
  have ht (v : Fin k → ℝ) : 0 ≤ D v := by
    have he : Tendsto (fun t : ℝ ↦ z + t • v) (𝓝[>] 0) (𝓝 z) := by
      have hc : Continuous (fun t : ℝ ↦ z + t • v) := by fun_prop
      simpa [ContinuousWithinAt] using (hc.continuousWithinAt (s:=Ioi 0) (x:=0))
    obtain ⟨a,ha,hv⟩ := ((show ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < a from self_mem_nhdsWithin).and (he.eventually h)).exists
    rw [map_add,map_smul,hz,zero_add,smul_eq_mul] at hv
    exact nonneg_of_mul_nonneg_right hv ha
  apply LinearMap.ext
  intro v
  have hn := ht (-v)
  rw [map_neg] at hn
  exact le_antisymm (neg_nonneg.mp hn) (ht v)

end Axis

end Strand

end Hinge

end Prism
end PMix.Fixed
