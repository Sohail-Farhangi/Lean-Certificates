module

public import PCoeff.DuskScales

/-! # Initial gaps stay separated almost everywhere at three scales -/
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
open Mosaic PMix.Fixed.Prism.Hinge.Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

namespace Dusk
variable {S : Finset (Fin k)} {δ D : ℝ}

open Radial
variable {α : Type*} {F₀ : Filter α} {a₀ u₀ b₀ : α → ℝ}

abbrev Endo (k : ℕ) := (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ)

theorem vanish (f : (Fin k → ℝ) →ₗ[ℝ] ℝ) :
    ∀ᵐ x ∂volume, f x = 0 → ∀ y, f y = 0 := by
  by_cases h : ∀ y, f y = 0
  · exact Eventually.of_forall fun _ _ ↦ h
  push Not at h
  obtain ⟨z,hz⟩ := h
  exact (avoid f z hz 0).mono fun _ hn he ↦ (hn he).elim

theorem uncrowded (p : Rows (Fin k)) (h : Corner F₀ a₀ u₀)
    (hb : Tendsto (fun t ↦ b₀ t / u₀ t) F₀ (𝓝 0))
    (F G H : Endo k) (he : ∀ y, F y + G y + H y = y) :
    ∀ᵐ x ∂volume, ∀ᶠ t in F₀,
      Uncrowded p (F x + a₀ t • G x + u₀ t • H x) (b₀ t) := by
  have hv : ∀ᵐ x ∂volume, ∀ i j : Fin k, ∀ᶠ t in F₀,
      (∃ y, diff p .top i j y ≠ 0) →
        k*b₀ t < |diff p .top i j (F x + a₀ t • G x + u₀ t • H x)| := by
    refine ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ ?_
    let f := diff p .top i j
    filter_upwards [vanish (f.comp F),vanish (f.comp G),vanish (f.comp H)] with x h₁ h₂ h₃
    by_cases hc : ∃ y, f y ≠ 0
    · obtain ⟨y,hy⟩ := hc
      have hn : f (F x) ≠ 0 ∨ f (G x) ≠ 0 ∨ f (H x) ≠ 0 := by
        by_contra! ha
        have hu : f (F y) = 0 := h₁ ha.1 y
        have hv : f (G y) = 0 := h₂ ha.2.1 y
        have hw : f (H y) = 0 := h₃ ha.2.2 y
        apply hy
        rw [← he y,map_add,map_add,hu,hv,hw,add_zero,add_zero]
      have ht : Tendsto (fun t ↦ k*b₀ t / u₀ t) F₀ (𝓝 0) := by
        simpa only [mul_div_assoc,mul_zero] using hb.const_mul (k:ℝ)
      filter_upwards [dominates h ht hn] with t ht _
      rw [map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
      exact ht
    exact Eventually.of_forall fun _ he ↦ (hc he).elim
  exact hv.mono fun _ hx ↦ eventually_all.mpr fun i ↦ eventually_all.mpr (hx i)

end Dusk

end Strand

end Hinge

end Prism
end PMix.Fixed
