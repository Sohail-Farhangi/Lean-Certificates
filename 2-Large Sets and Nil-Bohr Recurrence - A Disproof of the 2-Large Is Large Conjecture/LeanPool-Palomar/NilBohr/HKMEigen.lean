module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Simultaneous eigenvectors for abelian groups of isometries

Taking real and imaginary parts reduces the finite-dimensional step to
the spectral theorem for self-adjoint operators.
-/

@[expose] public section
noncomputable section
namespace NilBohr.HKM.Character

open Module InnerProductSpace ComplexConjugate
open scoped InnerProductSpace

variable {A E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem simultaneously {ι : Type} [FiniteDimensional ℂ E] [Nontrivial E]
    (S : ι → End ℂ E) (hs : ∀ i, (S i).IsSymmetric)
    (hcomm : ∀ i j v, S i (S j v) = S j (S i v))
    (n : ℕ) (hn : finrank ℂ E ≤ n) :
    ∃ u : E, u ≠ 0 ∧ ∀ i, ∃ z : ℂ, S i u = z • u := by
  induction n generalizing E with
  | zero => exact absurd hn (not_le.mpr finrank_pos)
  | succ n ih =>
    by_cases hall : ∀ i, ∃ z : ℂ, ∀ u, S i u = z • u
    · obtain ⟨u,hu⟩ : ∃ u : E, u ≠ 0 := exists_ne 0
      exact ⟨u,hu,fun i => ⟨_,(hall i).choose_spec u⟩⟩
    push Not at hall
    obtain ⟨i,hi⟩ := hall
    obtain ⟨z,hz⟩ : ∃ z : ℂ, (S i).HasEigenvalue z :=
      ⟨_,(hs i).hasEigenvalue_iSup_of_finiteDimensional⟩
    let V := (S i).eigenspace z
    have hV : V ≠ ⊤ := by
      intro h
      obtain ⟨v,hv⟩ := hi z
      exact hv (End.mem_eigenspace_iff.mp (show v ∈ V by rw [h]; trivial))
    have : Nontrivial V := Submodule.nontrivial_iff_ne_bot.mpr (End.hasEigenvalue_iff.mp hz)
    have hv (j : ι) (v : E) (h : v ∈ V) : S j v ∈ V := by
      apply End.mem_eigenspace_iff.mpr
      rw [hcomm, End.mem_eigenspace_iff.mp h,map_smul]
    obtain ⟨u,hu,he⟩ := ih (E := V) (fun j => (S j).restrict (hv j))
      (fun j => (hs j).restrict_invariant (hv j))
      (fun j k v => Subtype.ext (hcomm j k v)) (Nat.le_of_lt_succ ((Submodule.finrank_lt hV).trans_le hn))
    exact ⟨u.val,fun h => hu (Subtype.ext h),fun j => ⟨_,congrArg Subtype.val (he j).choose_spec⟩⟩

variable [AddCommGroup A] (U : A → E →ₗᵢ[ℂ] E)
    (h0 : ∀ v, U 0 v = v) (ha : ∀ a b v, U (a+b) v = U a (U b v))

include h0 ha in
theorem inner_move (a : A) (x y : E) :
    ⟪U a x,y⟫_ℂ = ⟪x,U (-a) y⟫_ℂ := by
  rw [← (U a).inner_map_map x (U (-a) y),← ha,add_neg_cancel,h0]

include h0 ha in
theorem isometry_eigen [FiniteDimensional ℂ E] [Nontrivial E] :
    ∃ u : E, u ≠ 0 ∧ ∀ a, ∃ z : ℂ, U a u = z • u := by
  let S (i : ℂ × A) : End ℂ E :=
    i.1 • (U i.2).toLinearMap + conj i.1 • (U (-i.2)).toLinearMap
  have hs (i : ℂ × A) : (S i).IsSymmetric := by
    intro v w
    simp only [S,LinearMap.add_apply, LinearMap.smul_apply,LinearIsometry.coe_toLinearMap,
      inner_add_left, inner_add_right,inner_smul_left,inner_smul_right,inner_move U h0 ha,
      neg_neg,starRingEnd_self_apply,add_comm]
  have hcomm (i j : ℂ × A) (v : E) : S i (S j v) = S j (S i v) := by
    have c (i : ℂ × A) (a : A) : S i (U a v) = U a (S i v) := by
      simp only [S,LinearMap.add_apply,LinearMap.smul_apply,LinearIsometry.coe_toLinearMap,
        map_add,map_smul,← ha,add_comm a]
    change S i (j.1 • U j.2 v + conj j.1 • U (-j.2) v) =
      j.1 • U j.2 (S i v) + conj j.1 • U (-j.2) (S i v)
    rw [map_add,map_smul,map_smul,c,c]
  obtain ⟨u,hu,h⟩ := simultaneously S hs hcomm _ le_rfl
  refine ⟨u,hu,fun a => ?_⟩
  obtain ⟨z,hz⟩ := h (1,a)
  obtain ⟨w,hw⟩ := h (Complex.I,a)
  change (1 : ℂ) • U a u + conj (1:ℂ) • U (-a) u = z • u at hz
  change Complex.I • U a u + conj Complex.I • U (-a) u = w • u at hw
  rw [one_smul,map_one,one_smul] at hz
  rw [Complex.conj_I,neg_smul] at hw
  refine ⟨(2:ℂ)⁻¹ * (z - Complex.I*w),?_⟩
  rw [mul_smul,sub_smul,mul_smul,← hz,← hw,smul_add,smul_neg,
    smul_smul,smul_smul,Complex.I_mul_I,neg_one_smul,neg_one_smul,neg_neg]
  rw [show U a u + U (-a) u - (-U a u + U (-a) u) = (2:ℂ) • U a u by rw [two_smul]; abel]
  rw [inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]

end NilBohr.HKM.Character
