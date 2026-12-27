module
public import Revision.UMComm

/-! A real linear functional vanishing on all periods vanishes identically on the tangent space. -/
@[expose] public section
noncomputable section
namespace Katznelson.Expressions
open Finset
open Set Filter Topology Function NilBohr NilBohr.Alweiss Witness


namespace Curves
open NormedSpace

variable {E : Type} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E]
namespace MatrixSet
variable (B : MatrixSet E)

def periods : Set E := {v | v ∈ B.tangent ∧ exp v = 1}

theorem period {u v : E} (hb : B.Abelian) (hu : u ∈ B.tangent) (hv : v ∈ B.tangent)
    (he : exp u = exp v) : u - v ∈ B.periods := by
  let +nondep : NormedAlgebra ℚ E := NormedAlgebra.restrictScalars ℚ ℝ E
  refine ⟨B.tangent.sub_mem hu hv,?_⟩
  rw [sub_eq_add_neg,exp_add_of_commute (B.comm hb hu hv).neg_right,he,
    ← exp_add_of_commute (Commute.refl v).neg_right,add_neg_cancel,exp_zero]

variable [FiniteDimensional ℝ E] [ProperSpace E]

theorem full (hb : B.Abelian) (hr : B.Return) :
    B.tangent ≤ Submodule.span ℝ B.periods := by
  let +nondep : NormedAlgebra ℚ E := NormedAlgebra.restrictScalars ℚ ℝ E
  intro v hv
  by_contra hn
  obtain ⟨φ,hφ,hk⟩ := Submodule.exists_le_ker_of_notMem hn
  have hh : exp v ∈ B.S := by simpa using hv 1
  have hl : ∀ᶠ x in 𝓝 (1:E), ‖φ (ln x)‖ < ‖φ v‖ := by
    have hc := (φ.continuous_of_finiteDimensional.continuousAt.comp
      (x:=1) ln_deriv.continuousAt).norm
    exact hc.eventually (gt_mem_nhds (by simp [ln_one,hφ]))
  have hu : ∀ᶠ x in 𝓝 (1:E), exp (ln x) = x ∧
      (x ∈ B.S → ln x ∈ B.tangent) ∧ ‖φ (ln x)‖ < ‖φ v‖ :=
    exp_ln.and (B.local_log.and hl)

  obtain ⟨n,⟨he,ht,hlt⟩,hn⟩ := ((hr _ hh).frequently hu |>.and_eventually
    (eventually_ge_atTop (1:ℕ))).exists
  have hp : (n:ℝ) • v - ln (exp v ^ n) ∈ B.periods := by
    apply B.period hb (B.tangent.smul_mem _ hv) (ht (B.power hh n))
    rw [Nat.cast_smul_eq_nsmul,exp_nsmul,he]
  have hz : φ ((n:ℝ) • v - ln (exp v ^ n)) = 0 := hk (Submodule.subset_span hp)
  rw [map_sub,map_smul,sub_eq_zero] at hz
  rw [← hz,norm_smul,Real.norm_of_nonneg (by positivity)] at hlt
  exact hlt.not_ge (le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast hn))

end MatrixSet

end Curves

end Katznelson.Expressions
end
