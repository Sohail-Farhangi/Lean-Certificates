module

public import PCoeff.BankCredit

/-! # Overdrawn reserve forces an absolute period -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Traverse
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock Matrix
open scoped Matrix Classical
variable {k n m : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {i j o w : Fin k}
  {x y z f τ : Fin k → ℝ} {A B U : List (Fin k)}
  {a b c d s t u : ℝ} {G F : Set ℝ}

namespace Bank
open Prism Region
variable {D T K E R : ℝ} {h g : Fin k → ℝ}


def high (D T : ℝ) (p : Rows (Fin k)) (x h : Fin k → ℝ) (w : Fin k) :=
  D < x w ∧ cap k D T < credit D p x h w

theorem high.traits (ha : high D T p x h w) (hp : p.Valid) (hd : 0 < D) (ht : 0 < T)
    (hs : Safe D T x h) :
    |p.jump x w| = tails D p x ∧ credit D p x h w = (x w - D) * h w := by
  have he : |p.jump x w| = tails D p x := by
    by_contra hm
    have h₁ := ha.2
    rw [credit,ite_eq_right hm,cap] at h₁
    have h₂ := mul_le_mul (tails_le hp hd x) (hs.2 w ha.1) (hs.1 w).le (by positivity)
    linarith only [h₁,h₂,mul_pos hd ht]
  exact ⟨he,by rw [credit,ite_eq_left he]⟩

theorem end_bound (hp : p.Valid) (hd : 0 < D) (hw : D < x w)
    (he : Ends p w j) : tails D p x ≤ k*D := by
  obtain ⟨s,A,B,rfl⟩ := he
  cases s
  · simp only [tails,orient,tail_zero hw,zero_add]
    exact tail_small hd x hp.2.1
  simp only [tails,orient,tail_zero hw,add_zero]
  exact tail_small hd x hp.1

theorem high.lock (ha : high D T p x (height p z) w) (hp : p.Valid) (hd : 0 < D)
    (ht : 0 < T) (hs : Safe D T x (height p z)) (hx : ∀ i, 0 < x i)
    (hw : Ends p w j) (hT : height p z ⬝ᵥ f ≤ T)
    (he : volumeLoss p x f s + |s| ≤ D) : multiple p f w := by
  obtain ⟨h₁,h₂⟩ := ha.traits hp hd ht hs
  have h₃ := h₁.le.trans (end_bound hp hd ha.1 hw)
  have h₄ := ha.2
  rw [h₂,cap] at h₄
  have h₅ := hs.1 w
  apply forced hp hx hs.1 (s:=s)
  refine ⟨T * (k*D) / height p z w,by positivity,?_,?_⟩
  · rw [div_mul_cancel₀ _ h₅.ne']
    exact mul_le_mul hT h₃ (abs_nonneg _) ht.le
  rw [← lt_sub_iff_add_lt',← mul_div_assoc,div_lt_iff₀ h₅]
  linarith only [h₄,mul_le_mul_of_nonneg_right he h₅.le,mul_pos hd ht]

end Bank

end Traverse
end PMix.Fixed
