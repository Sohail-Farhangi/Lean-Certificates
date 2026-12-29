module
public import Covers.ParityMatch

/-! Interpolating the two quotient neighbours; the endpoints are exact. -/
@[expose] public section
noncomputable section
namespace Katznelson.FourCopies

structure Ramp (F : ℤ) (ε : ℝ) where
  ψ : ℤ → ℝ
  inside : ∀ i, 0 ≤ i → i < F → 0 ≤ ψ i ∧ ψ i ≤ 1
  bottom : ψ 0 = 0
  top : ψ (F-1) = 1
  smooth : ∀ i j, 0 ≤ i → i < F → 0 ≤ j → j < F → |j - i| ≤ 1 → |ψ i - ψ j| ≤ ε

variable {ε : ℝ} {F d e b k : ℤ}

theorem Ramp.cyclic (r : Ramp F ε) (hp : 0 ≤ ε)
    (hd : 0 ≤ d) (hl : d < F) (he : 0 ≤ e) (hm : e < F)
    (hb : -1 ≤ b ∧ b ≤ 1) (hk : -1 ≤ k ∧ k ≤ 1)
    (hs : e = d + b - F*k) : Bridge ε (r.ψ d) (r.ψ e) k := by
  refine ⟨r.inside _ hd hl,r.inside _ he hm,hk,?_,?_,?_⟩
  · rintro rfl
    rw [mul_zero,sub_zero] at hs
    exact r.smooth _ _ hd hl he hm (abs_le.mpr (by omega))
  · rintro rfl
    rw [mul_one] at hs
    rw [show d = F-1 by omega,show e = 0 by omega,r.top,r.bottom,sub_self]
    exact ⟨hp,hp⟩
  rintro rfl
  rw [mul_neg_one] at hs
  rw [show d = 0 by omega,show e = F-1 by omega,r.top,r.bottom,sub_self]
  exact ⟨hp,hp⟩

end Katznelson.FourCopies
end
