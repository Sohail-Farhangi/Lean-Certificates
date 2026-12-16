module
public import Katznelson.FreeGenerator

@[expose] public section
noncomputable section
namespace NilBohr.Alweiss
open Finset

variable {N : ℕ}

theorem near_zero {ε : ℝ} (hε : 0 < ε) (N : ℕ) : ∃ θ : Torus N, ‖θ‖ ≤ ε ∧ Free θ := by
  obtain ⟨t,rfl,ht,hind⟩ := tiny_frequency hε N
  refine ⟨torusPoint t.len t.freq,?_,?_⟩
  · apply (pi_norm_le_iff_of_nonneg hε.le).mpr
    intro i
    rw [torusPoint,UnitAddCircle.norm_eq]
    exact (round_le _ 0).trans (by simpa using (ht i i.isLt).le)
  intro w hz
  let a : ℕ → ℤ := fun i => if hi : i < t.len then w ⟨i,hi⟩ else 0
  have ha (i : Fin t.len) : a i = w i := by simp [a]
  let q : ℝ →+ UnitAddCircle := QuotientAddGroup.mk' _
  have hzero : q (∑ j ∈ Finset.range t.len, (a j : ℝ) * t.freq j) = 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => (a j : ℝ) * t.freq j)]
    simp only [map_sum, ha, ← zsmul_eq_mul, map_zsmul]
    exact hz
  obtain ⟨l,hl⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp (show
    ((∑ j ∈ Finset.range t.len, (a j : ℝ) * t.freq j : ℝ) : UnitAddCircle) = 0 from hzero)
  have hsub := hind a l (by simpa only [zsmul_eq_mul,mul_one] using hl.symm)
  funext i
  exact (ha i).symm.trans (hsub i (Nat.zero_le _) i.isLt)

end NilBohr.Alweiss
end
