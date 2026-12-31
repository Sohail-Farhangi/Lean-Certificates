module

public import PCoeff.IncidenceAvoid
public import PCoeff.IncidenceJoint

/-! # Continuity of normalized test vectors -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Incidence
open Metric Radial
open scoped Classical
variable {k : ℕ} {x y z v w : Space k} {f g : Space k →L[ℝ] ℝ}
  {a b c d r s t u C D K L M R S U V ε : ℝ}
  {μ ν : Measure (Space k)} {E F X Y : Set (Space k)}

variable {B : Kernel k}

variable {i j m n : ℕ}

variable {P G H : Kernel k} {δ : ℝ}


variable {ι : Type*} {l : Filter ι} {F₁ F₂ : ι → (Space k →L[ℝ] ℝ)} {X₁ X₂ : ι → Space k}

theorem apply_lim (hf : Tendsto F₁ l (𝓝 f)) (hx : Tendsto X₁ l (𝓝 x)) :
    Tendsto (fun i ↦ F₁ i (X₁ i)) l (𝓝 (f x)) := by
  have he : Continuous (fun p : (Space k →L[ℝ] ℝ) × Space k ↦ p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  exact (he.tendsto (f,x)).comp (hf.prodMk_nhds hx)

theorem kernel_lim {A : ι → Kernel k} (h : Tendsto A l (𝓝 B))
    (hx : Tendsto X₁ l (𝓝 x)) :
    Tendsto (fun i ↦ A i (X₁ i)) l (𝓝 (B x)) := by
  have he : Continuous (fun p : Kernel k × Space k ↦ p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  exact (he.tendsto (B,x)).comp (h.prodMk_nhds hx)

theorem flip_lim {A : ι → Kernel k} (h : Tendsto A l (𝓝 B)) :
    Tendsto (fun i ↦ (A i).flip) l (𝓝 B.flip) :=
  ((ContinuousLinearMap.flipₗᵢ ℝ (Space k) (Space k) ℝ).continuous.tendsto B).comp h

def normalize (f : Space k →L[ℝ] ℝ) (x : Space k) := (f x)⁻¹ • x

theorem unit_lim (hf : Tendsto F₁ l (𝓝 f)) (hx : Tendsto X₁ l (𝓝 x))
    (he : f x ≠ 0) :
    Tendsto (fun i ↦ normalize (F₁ i) (X₁ i)) l (𝓝 (normalize f x)) ∧
      ∀ᶠ i in l, F₁ i (normalize (F₁ i) (X₁ i)) = 1 := by
  have h := apply_lim hf hx
  refine ⟨(h.inv₀ he).smul hx,?_⟩
  filter_upwards [h.eventually_ne he] with i hi
  rw [normalize,map_smul,smul_eq_mul,inv_mul_cancel₀ hi]

end Incidence

end PMix.Fixed
