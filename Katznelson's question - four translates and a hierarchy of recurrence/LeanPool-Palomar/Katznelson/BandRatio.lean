module
public import Katznelson.BandFourier

/-! Hoffman's bound for the symmetric part of a possibly directed Cayley average. Repeated steps are allowed. -/
@[expose] public section
noncomputable section
namespace Katznelson.Channels
open Finset
open scoped ENNReal ComplexConjugate

variable {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I]

def edges (s : I → G) (x y : G) := ∃ i, y = x + s i
def eigen (s : I → G) (ψ : Dual G) := mean fun i => ψ (s i)

theorem zero_inner {A : Finset G} {s : I → G} (h : ∀ x ∈ A, ∀ y ∈ A, ¬edges s x y) :
    ∑ ψ : Dual G, power A ψ * (eigen s ψ).re = 0 := by
  have he : ∑ ψ : Dual G, (power A ψ : ℂ) * eigen s ψ = 0 := by
    simp only [eigen,mean,← mul_div_assoc,mul_sum,← sum_div]
    rw [sum_comm]
    rw [sum_eq_zero (fun i _ => power_no_hit (d:=s i)
      (fun x hx hh => h x hx _ hh ⟨i,rfl⟩)),zero_div]
  simpa only [Complex.re_sum,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,zero_mul,sub_zero,Complex.zero_re] using congrArg Complex.re he

theorem eigen_norm (s : I → G) (ψ : Dual G) : ‖eigen s ψ‖ ≤ 1 :=
  mean_small _ (fun _ => (ψ.norm_apply _).le)

omit [Fintype G] in
theorem eigen_zero [Nonempty I] (s : I → G) : eigen s 0 = 1 := by
  simpa only [eigen,AddChar.zero_apply] using (mean_trivial (I:=I))

theorem ratio [Nonempty I] {s : I → G} {a : ℝ} (ha : 0 ≤ a)
    (hs : ∀ ψ, -a ≤ (eigen s ψ).re) {A : Finset G}
    (h : ∀ x ∈ A, ∀ y ∈ A, ¬edges s x y) :
    (A.card:ℝ) ≤ Fintype.card G * (a/(1+a)) := by
  have hb : power A 0 * ((eigen s 0).re+a) ≤
      ∑ ψ : Dual G, power A ψ * ((eigen s ψ).re+a) :=
    single_le_sum (f:=fun ψ => power A ψ * ((eigen s ψ).re+a))
      (fun ψ _ => mul_nonneg (sq_nonneg _) (by linarith [hs ψ])) (mem_univ _)
  simp only [eigen_zero,Complex.one_re,power_zero,mul_add,sum_add_distrib,
    zero_inner h,zero_add,← sum_mul,power_sum] at hb
  by_cases he : A.card = 0
  · rw [he,Nat.cast_zero]; positivity
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < (A.card:ℝ) by positivity)
  linarith

theorem thin [Nonempty I] {s : I → G} {a : ℝ} (ha : 0 ≤ a)
    (hs : ∀ ψ, -a ≤ (eigen s ψ).re) :
    Thin (edges s) (ENNReal.ofReal a) := by
  intro A h
  have h1 := (ratio ha hs h).trans (mul_le_mul_of_nonneg_left
    (show a/(1+a) ≤ a from div_le_self ha (by linarith)) (Nat.cast_nonneg _))
  have h2 := ENNReal.ofReal_le_ofReal h1
  rwa [ENNReal.ofReal_natCast,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast] at h2

end Katznelson.Channels
end
