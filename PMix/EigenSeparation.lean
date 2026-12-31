module

public import PMix.Conjugates
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-!
# Conjugates separate nonzero integral rows (§3)

The images of one right eigenvector under a full family of embeddings are
eigenvectors of the same real matrix, with distinct eigenvalues. They span
the entire real coordinate space. An integral row killing the original
eigenvector therefore kills every coordinate vector.
-/

@[expose] public section
noncomputable section

open Finset Matrix
open scoped Matrix Polynomial

namespace PMix.Rounding

variable {d : ℕ} {D : Matrix (Fin d) (Fin d) ℤ}
  {K : Type*} [Field K] {v : Fin d → K} {β : K} {ι : Type*}

theorem RightEigen.independent_images (hv : RightEigen D v β) (hne : v ≠ 0)
    (σ : ι → K →+* ℝ) (hinj : Function.Injective (fun i ↦ σ i β)) :
    LinearIndependent ℝ (fun i j ↦ σ i (v j)) := by
  let f := (D.map (Int.cast : ℤ → ℝ)).mulVecLin
  apply Module.End.eigenvectors_linearIndependent' f _ hinj
  intro i
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
  · funext j
    exact hv.map (σ i) j
  · intro he
    apply hne
    funext j
    apply (σ i).injective
    exact (congrFun he j).trans (map_zero (σ i)).symm

/-- Any index type of cardinality `d` can be used, e.g. the infinite places
of a totally real number field of degree `d`. -/
theorem RightEigen.evalRow_ne_zero_of_card [Fintype ι] (hv : RightEigen D v β)
    (hne : v ≠ 0) (σ : ι → K →+* ℝ) (hcard : Fintype.card ι = d)
    (hinj : Function.Injective (fun i ↦ σ i β)) :
    ∀ k : Fin d → ℤ, k ≠ 0 → evalRow v k ≠ 0 := by
  intro k hk he
  let a (j : Fin d) : ℝ := k j
  have hs := (hv.independent_images hne σ hinj).span_eq_top_of_card_eq_finrank'
    (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hcard])
  have hall (x : Fin d → ℝ) : a ⬝ᵥ x = 0 := by
    have hx : x ∈ Submodule.span ℝ (Set.range fun i j ↦ σ i (v j)) := hs.symm ▸
      Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact (map_evalRow (σ i) v k).symm.trans (by rw [he, map_zero])
    | zero => rw [dotProduct_zero]
    | add x y _ _ h₁ h₂ => rw [dotProduct_add, h₁, h₂, add_zero]
    | smul r x _ hx => rw [dotProduct_smul, hx, smul_zero]
  apply hk
  funext j
  have hj := hall (Pi.single j 1)
  rw [dotProduct_single_one] at hj
  exact_mod_cast (show (k j : ℝ) = 0 from hj)

/-- In particular, `d` distinct real conjugates suffice. -/
theorem RightEigen.evalRow_ne_zero (hv : RightEigen D v β) (hne : v ≠ 0)
    (σ : Fin d → K →+* ℝ) (hinj : Function.Injective (fun i ↦ σ i β)) :
    ∀ k : Fin d → ℤ, k ≠ 0 → evalRow v k ≠ 0 :=
  hv.evalRow_ne_zero_of_card hne σ (Fintype.card_fin d) hinj

section Companion

variable {p : ℤ[X]}

/-- Companion matrix for the column action of multiplication by `X` in
the ordered power basis `1, X, …, X^(d-1)`. -/
def powerCompanion (d : ℕ) (p : ℤ[X]) : Matrix (Fin d) (Fin d) ℤ :=
  Matrix.of fun i j ↦ if hj : j.val + 1 < d then
    (if i = ⟨j.val + 1, hj⟩ then 1 else 0) else -p.coeff i.val

/-- The power row of any root is a left eigenvector. The last column
uses exactly the monic polynomial relation. -/
theorem powerCompanion_left {R : Type*} [CommRing R] {x : R} (hp : p.Monic)
    (hd : p.natDegree = d) (hx : Polynomial.aeval x p = 0) :
    (fun i : Fin d ↦ x ^ i.val) ᵥ* (powerCompanion d p).map (Int.cast : ℤ → R) =
      x • (fun i : Fin d ↦ x ^ i.val) := by
  funext j
  simp only [vecMul, dotProduct, powerCompanion, Matrix.map_apply, Matrix.of_apply,
    Pi.smul_apply, smul_eq_mul]
  by_cases hj : j.val + 1 < d
  · simp [hj, pow_succ']
  · have hlast : j.val + 1 = d := by omega
    have hsum : (∑ i : Fin d, (p.coeff i.val : R) * x ^ i.val) + x ^ d = 0 := by
      rw [Polynomial.aeval_eq_sum_range, sum_range_succ, hp.coeff_natDegree, one_smul, hd,
        ← Fin.sum_univ_eq_sum_range] at hx
      simpa only [zsmul_eq_mul] using hx
    simp only [dite_eq_right hj, Int.cast_neg, mul_neg, sum_neg_distrib]
    rw [← pow_succ', hlast, neg_eq_iff_add_eq_zero]
    simpa only [mul_comm, add_comm] using hsum

theorem powerCompanion_eigen {l : ℝ} (hp : p.Monic) (hd : p.natDegree = d)
    (hl : Polynomial.aeval l p = 0) : Eigen (powerCompanion d p) l :=
  powerCompanion_left hp hd hl

/-- The left kernel of `D - xI` over an integral domain gives a right
kernel over that same domain; no denominator clearing is necessary. -/
theorem powerCompanion_right {R : Type*} [CommRing R] [IsDomain R] {x : R}
    (hd₀ : 0 < d) (hp : p.Monic) (hd : p.natDegree = d) (hx : Polynomial.aeval x p = 0) :
    ∃ w : Fin d → R, w ≠ 0 ∧ (powerCompanion d p).map (Int.cast : ℤ → R) *ᵥ w = x • w := by
  let A := (powerCompanion d p).map (Int.cast : ℤ → R)
  have hdet : (A - x • 1).det = 0 := by
    apply Matrix.exists_vecMul_eq_zero_iff.mp
    refine ⟨fun i ↦ x ^ i.val, ?_, ?_⟩
    · intro hzero
      have := congrFun hzero ⟨0, hd₀⟩
      simp at this
    · rw [vecMul_sub, vecMul_smul, vecMul_one, sub_eq_zero]
      exact powerCompanion_left hp hd hx
  obtain ⟨w, hw, he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at he
  exact ⟨w, hw, he⟩

/-- Work over the integral closure to obtain a right eigenvector all of
whose entries are integral over ℤ. -/
theorem powerCompanion_integral_right (hd₀ : 0 < d) (hp : p.Monic) (hd : p.natDegree = d)
    (hβ : Polynomial.aeval β p = 0) :
    ∃ v : Fin d → K, RightEigen (powerCompanion d p) v β ∧ v ≠ 0 ∧
      ∀ i, IsIntegral ℤ (v i) := by
  let R := integralClosure ℤ K
  have hi : IsIntegral ℤ β := ⟨p, hp, hβ⟩
  let x : R := ⟨β, hi⟩
  have hx : Polynomial.aeval x p = 0 := by
    apply Subtype.ext
    exact (Polynomial.coe_aeval_mk_apply (S := R) (p := p) β hi).trans hβ
  obtain ⟨w, hw, he⟩ := powerCompanion_right hd₀ hp hd hx
  refine ⟨fun i ↦ (w i : K), ?_, ?_, fun i ↦ (w i).property⟩
  · intro i
    have hi' := congrArg R.val (congrFun he i)
    simp only [mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
      map_sum, map_mul, map_intCast] at hi'
    exact hi'
  · intro hzero
    exact hw (funext fun i ↦ Subtype.ext (congrFun hzero i))

end Companion

end PMix.Rounding
