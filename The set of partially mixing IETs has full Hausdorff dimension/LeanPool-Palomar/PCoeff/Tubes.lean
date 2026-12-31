module

public import PCoeff.Density
public import PCoeff.LiftedMass

/-! # A close-pair estimate at a fixed finite resolution -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {P : Law ι} {Q : Law κ} {y : ι → Space d} {t : κ → ℝ} {r s R A J τ : ℝ}

variable {F : ι → Space d → ℝ} {D : ι → ι → ℝ} {a V : ℝ}


structure Tubes (D : ι → ι → ℝ) (y : ι → Space d) (c : Space d)
    (R V r : ℝ) : Prop where
  unit : ∀ i j, D i j ∈ Icc (0:ℝ) 1
  symm : ∀ i j, D i j = D j i
  radius : ∀ i, ‖c‖ + ‖y i‖ + 2*r + 1 ≤ R
  cover : ∀ z, ∃ U : Set (Space d), MeasurableSet U ∧ volume U ≠ ⊤ ∧ volume.real U ≤ V ∧
    ∀ i j z' (a b : ℝ), D i j ≠ 0 → a ∈ Icc (1:ℝ) 2 → b ∈ Icc (1:ℝ) 2 →
      ‖c + a • z + y i‖ < 2*r → ‖c + b • z' + y j‖ < 2*r → z' ∈ U

theorem tubes_norm {a : ℝ} {c y z : Space d}
    (ha : 1 ≤ a) (h : ‖c + a • z + y‖ < 2*r) :
    ‖z‖ ≤ ‖c‖ + ‖y‖ + 2*r := by
  have h₁ := norm_sub_le (c+a • z+y) y
  have h₂ := norm_sub_le (c+a • z) c
  rw [add_sub_cancel_right] at h₁
  rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans ha)] at h₂
  linarith only [h₁,h₂,h,le_mul_of_one_le_left (norm_nonneg z) ha]

omit [Fintype ι] in
theorem Tubes.lifts {c : Space d} (H : Tubes D y c R V r) (hr : 0 < r)
    (Q : Law κ) (ht : ∀ i, t i ∈ Icc (1:ℝ) 2) :
    Lifts (fun i ↦ cloud Q t r c (y i)) D R V := by
  refine ⟨fun _ ↦ cloud_cont hr _ _ _ _,fun _ _ ↦ cloud_nn hr _ _ _ _ _,H.unit,H.symm,?_,?_⟩
  · intro i z h
    obtain ⟨j,hj⟩ := cloud_support hr h
    exact (add_le_add (tubes_norm (ht j).1 hj) le_rfl).trans (H.radius i)
  intro z
  obtain ⟨U,hU,hf,hV,h⟩ := H.cover z
  refine ⟨U,hU,hf,hV,?_⟩
  intro i j z' hij hi hj
  obtain ⟨l,hl⟩ := cloud_support hr hi
  obtain ⟨m,hm⟩ := cloud_support hr hj
  exact h i j z' _ _ hij (ht l) (ht m) hl hm

end Radial

end PMix.Fixed
