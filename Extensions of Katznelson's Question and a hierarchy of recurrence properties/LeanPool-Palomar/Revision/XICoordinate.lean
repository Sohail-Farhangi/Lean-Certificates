module
public import Revision.XIClear
public import Mathlib.RingTheory.Coprime.Lemmas

/-! Every divisor supported on one coordinate is invariant under arbitrary changes in the other coordinates. -/
@[expose] public section
noncomputable section
namespace Katznelson.Substitutions
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MvPolynomial

variable {I : Type} {i j : I} {f g : R} {w m : I → ℕ} {p q : M I}

theorem specialize (hd : p ∣ atX i g) (hg : g ≠ 0)
    (y : I → M I) (hy : y i = X i) : aeval y p = p := by
  let A : M I →ₐ[ℚ] Polynomial (M I) := aeval (fun j =>
    Polynomial.C (y j) + Polynomial.X * Polynomial.C (X j - y j))
  have he : A (atX i g) = Polynomial.C (atX i g) := by
    rw [on_atX]
    simp [A,hy,atX]
    have he : Polynomial.aeval (Polynomial.C (X i) : Polynomial (M I)) =
        ((Algebra.ofId (M I) (Polynomial (M I))).restrictScalars ℚ).comp
          (Polynomial.aeval (X i : M I) : R →ₐ[ℚ] M I) := by
      ext; simp
    exact DFunLike.congr_fun he g
  have hv := map_dvd A hd
  rw [he] at hv
  have hl := Polynomial.natDegree_le_of_dvd hv (by simpa using atX_ne i hg)
  rw [Polynomial.natDegree_C] at hl
  have hh : ∀ (x : M I), Polynomial.eval x (A p) =
      aeval (fun j => y j + x * (X j - y j)) p := by
    intro x
    have e : ((Polynomial.aeval x).restrictScalars ℚ).comp A =
        aeval (fun j => y j + x * (X j - y j)) := by
      ext
      simp [A]
    rw [← Polynomial.coe_aeval_eq_eval]
    exact DFunLike.congr_fun e p
  have h0 := hh 0
  have h1 := hh 1
  have eid : (aeval (X : I → M I)) = AlgHom.id ℚ (M I) := by ext; simp
  rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hl)] at h0 h1
  simp only [Polynomial.eval_C,zero_mul,add_zero,one_mul,add_sub_cancel,eid,AlgHom.id_apply] at h0 h1
  exact h0.symm.trans h1


end Katznelson.Substitutions
end
