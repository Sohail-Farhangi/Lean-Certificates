module
public import Katznelson.BandProduct
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-! Character weights of a finite set, with the diagonal and all avoided translates evaluated exactly. -/
@[expose] public section
noncomputable section
namespace Katznelson.Channels
open Finset
open scoped ENNReal ComplexConjugate

variable {G : Type} [AddCommGroup G] [Fintype G]
abbrev Dual (G : Type) [AddCommGroup G] := AddChar G ℂ

def power (A : Finset G) (ψ : Dual G) : ℝ := ‖∑ x ∈ A, ψ x‖^2

omit [Fintype G] in
theorem power_zero (A : Finset G) : power A 0 = (A.card:ℝ)^2 := by simp [power]

theorem expansion (A : Finset G) (d : G) :
    ∑ ψ : Dual G, (power A ψ:ℂ) * ψ d =
      ∑ x ∈ A, ∑ y ∈ A, ∑ ψ : Dual G, ψ (x-y+d) := by
  have he (ψ : Dual G) :
      (power A ψ:ℂ) * ψ d = ∑ x ∈ A, ∑ y ∈ A, ψ (x-y+d) := by
    rw [power,Complex.sq_norm,← Complex.mul_conj,map_sum,sum_mul,sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum,sum_mul]
    refine sum_congr rfl fun y _ => ?_
    rw [sub_eq_add_neg,AddChar.map_add_eq_mul,AddChar.map_add_eq_mul,
      AddChar.map_neg_eq_inv,AddChar.inv_apply_eq_conj]
  simp_rw [he]
  rw [sum_comm]
  exact sum_congr rfl (fun _ _ => sum_comm)

theorem power_sum (A : Finset G) :
    ∑ ψ : Dual G, power A ψ = A.card * (Fintype.card G:ℝ) := by
  classical
  have h := expansion A 0
  simp only [AddChar.map_zero_eq_one,mul_one,add_zero] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,h,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_natCast]
  have he (x : G) (hx : x ∈ A) :
      ∑ y ∈ A, ∑ ψ : Dual G, ψ (x-y) = (Fintype.card G:ℂ) := by
    simp only [AddChar.sum_apply_eq_ite,sub_eq_zero,sum_ite_eq,hx,↓reduceIte]
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul]

theorem power_no_hit {A : Finset G} {d : G}
    (h : ∀ x ∈ A, x+d ∉ A) :
    ∑ ψ : Dual G, (power A ψ:ℂ) * ψ d = 0 := by
  rw [expansion]
  refine sum_eq_zero fun x hx => sum_eq_zero fun y hy => ?_
  apply AddChar.sum_apply_eq_zero_iff_ne_zero.mpr
  intro he
  rw [sub_add_eq_add_sub,sub_eq_zero] at he
  exact h x hx (he.symm ▸ hy)

end Katznelson.Channels
end
