module
public import Katznelson.BandSpectrum

/-! Nonzero eigenvectors have a nonzero Fourier coefficient. -/
@[expose] public section
noncomputable section
namespace Katznelson.Channels
open Finset
open scoped ENNReal ComplexConjugate

variable {X U : Type} [AddCommGroup X] [Fintype X] [Fintype U]

def project (f : X → ℂ) (ψ : Dual X) := ∑ x, f x * ψ (-x)

theorem detects {f : X → ℂ} (h : f ≠ 0) : ∃ ψ, project f ψ ≠ 0 := by
  classical
  by_contra! he
  apply h
  funext z
  have hc : ∑ ψ : Dual X, project f ψ * ψ z = f z * (Fintype.card X:ℂ) := by
    simp only [project,sum_mul,mul_assoc,← AddChar.map_add_eq_mul]
    rw [sum_comm]
    simp only [← mul_sum,AddChar.sum_apply_eq_ite,neg_add_eq_zero, mul_ite,mul_zero,
      sum_ite_eq',mem_univ,↓reduceIte]
  simp only [he,zero_mul,sum_const_zero] at hc
  exact (mul_eq_zero.mp hc.symm).resolve_right (by exact_mod_cast Fintype.card_ne_zero)

theorem project_shift (f : X → ℂ) (ψ : Dual X) (d : X) :
    ∑ x, f (x+d) * ψ (-x) = project f ψ * ψ d := by
  rw [project,sum_mul]
  refine Fintype.sum_equiv (Equiv.addRight d) _ _ fun x => ?_
  rw [show (Equiv.addRight d) x = x + d from rfl,mul_assoc,← AddChar.map_add_eq_mul]
  congr 2
  abel

theorem character_value {f : X → ℂ} (hf : f ≠ 0) {s : U → X} {a : ℂ}
    (h : ∀ x, mean (fun j => f (x+s j)) = a * f x) :
    ∃ ψ, a = eigen s ψ := by
  obtain ⟨ψ,hψ⟩ := detects hf
  refine ⟨ψ,mul_left_cancel₀ hψ ?_⟩
  calc
    project f ψ * a = ∑ x, (a*f x) * ψ (-x) := by
      rw [project,sum_mul]
      exact sum_congr rfl (fun _ _ => by ring)
    _ = project f ψ * eigen s ψ := by
      simp only [← h,mean,div_mul_eq_mul_div,sum_mul,← sum_div]
      rw [sum_comm]
      simp only [project_shift,eigen,mean,← mul_sum,← mul_div_assoc]

theorem every_eigenvalue {B : ℕ} {β : ℝ} {s : Fin B → U → X}
    (hs : Fair s β) (hb : 0 < B) (hp : 0 ≤ β) {f : X → ℂ} (hf : f ≠ 0)
    {a : ℂ} (h : ∀ x, mean (fun j => f (x+mixed s j)) = a * f x) :
    ∃ r : ℝ, r ∈ Set.Icc 0 1 ∧ ‖a - r‖ ≤ 1/(B:ℝ) + β := by
  obtain ⟨ψ,rfl⟩ := character_value hf h
  exact mixed_value hs hb hp ψ

end Katznelson.Channels
end
