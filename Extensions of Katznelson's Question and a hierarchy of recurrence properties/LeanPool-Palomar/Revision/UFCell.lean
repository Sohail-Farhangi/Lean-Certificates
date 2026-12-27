module
public import Revision.UTower
public import Mathlib.MeasureTheory.Measure.Decomposition.Hahn

/-! A high relative density cell by Hahn decomposition; no absolute lower bound on the later return is needed. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace Levels
open scoped ENNReal
variable {Z Y : Process}

structure Factor (Y Z : Process) where
  π : Y.Y → Z.Y
  mp : MeasurePreserving π Y.μ Z.μ
  eq : ∀ j : ℤ, ∀ᵐ y ∂Y.μ, π (Y.R j y) = Z.R j (π y)

namespace Factor
variable (p : Factor Y Z)

def High (A : Set Y.Y) (B : Set Z.Y) (n : ℕ) :=
  ∀ C : Set Z.Y, MeasurableSet C → C ⊆ B → (n : ℝ≥0∞) * Y.μ (p.π ⁻¹' C \ A) ≤ Z.μ C

theorem cell {A : Set Y.Y} {B : Set Z.Y} (hb : MeasurableSet B)
    {n : ℕ} (h : (n : ℝ≥0∞) * Y.μ (p.π ⁻¹' B \ A) < Z.μ B) :
    ∃ D, Z.Pos D ∧ p.High A D n := by
  let ν := (Y.μ.restrict Aᶜ).map p.π
  have hv (C : Set Z.Y) (hc : MeasurableSet C) :
      (n • ν) C = (n : ℝ≥0∞) * Y.μ (p.π ⁻¹' C \ A) := by
    rw [Measure.smul_apply,nsmul_eq_mul]
    unfold ν
    rw [Measure.map_apply p.mp.measurable hc,Measure.restrict_apply (p.mp.measurable hc)]
    rfl
  obtain ⟨D,hd,hd',hd''⟩ := hahn_decomposition Z.μ (n • ν)
  refine ⟨D,⟨hd,?_⟩,fun C hc hs => by rw [← hv C hc]; exact hd' C hc hs⟩
  by_contra! hz
  have he : Z.μ (B \ D) = Z.μ B := measure_sdiff_null (nonpos_iff_eq_zero.mp hz)
  rw [← hv _ hb] at h
  exact h.not_ge (he ▸ (hd'' (B \ D) (hb.diff hd) (fun _ hx => hx.2)).trans
    (measure_mono Set.sdiff_subset))

end Factor
end Levels

end Katznelson.Lifting
end
