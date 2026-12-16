module
public import Katznelson.Score
public import Katznelson.Guide

/-! On the early axes the walk's heights are reliable. On the next
axis the whole selected vector is bounded away from zero. -/
@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation.Rows
open Finset
variable {n M s N J U P R : ℕ}

variable (H : Rows n M s) {B D L : ℕ} {z : H.Seed P} {x y : H.V} {a : Move n}

theorem earlier (hb : 0 < B) {j : Fin n} (hx : j.val < H.level z B D L x) :
    H.Bad j z (D+n*B) (L+8*(n*B)) x := by
  have ht : j.val*B < H.score z B D L x := by
    exact_mod_cast (lt_div_iff₀ (by positivity : (0:ℝ) < B)).mp hx
  rcases (H.score_ok z B D L x).2 with h₀|⟨i,u,he,d,hd,hu⟩
  · omega
  have h₁ : j.val ≤ i.val := by
    by_contra! ha
    have := Nat.mul_le_mul_right B (show i.val+1 ≤ j.val from ha)
    omega
  have h₂ : u ≤ n*B := by
    have := Nat.mul_le_mul_right B (show i.val+1 ≤ n from i.isLt)
    omega
  obtain ⟨e,hd'⟩ := encode (U := D+n*B) d (by intro t; specialize hd t; omega)
  refine ⟨i,h₁,e,fun q => ?_⟩
  rw [hd']
  apply (hu q).trans
  push_cast
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (by exact_mod_cast h₂ : (u:ℝ) ≤ n*(B:ℝ)) (by norm_num)) _

theorem lower (hb : 0 < B) {i : Fin n} (hx : H.level z B D L x < (i.val:ℝ)+1)
    (d : Fin n → ℤ) (hd : ∀ j, |d j| ≤ (D:ℤ)) :
    (L:ℝ) < ‖H.vec z i x d‖ := by
  by_contra! he
  have ht : H.score z B D L x < (i.val+1)*B := by
    exact_mod_cast (div_lt_iff₀ (by positivity : (0:ℝ) < B)).mp hx
  have hf : H.Dim z D L x i 0 :=
    ⟨d,by simpa using hd,by simpa using (pi_norm_le_iff_of_nonneg (by positivity)).mp he⟩
  have := H.charged hf B
  omega

end Katznelson.FiniteRotation.Rows
end
