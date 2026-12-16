module
public import Katznelson.Sensitive
public import Katznelson.TakeRecord

@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation.Table
open Finset Classical

variable {n M N J U P R K D : ℕ} [NeZero M] {s : Rates n} {z : Paint n M P}
    {r ε : ℝ} {j : Fin n}

def Edge (z : Paint n M P) (s : Rates n) (K D : ℕ) (r : ℝ) (j : Fin n)
    (x y : V n M) (e : ℤ) :=
  Region z s K D r j x ∧ Region z s K D r j y ∧ ∃ d, Move s x y d ∧ d j = e

theorem edge_bound (x y : V n M) (e : ℤ) (h : Edge z s K D r j x y e) : |e| ≤ 1 := by
  obtain ⟨_,_,d,hd,rfl⟩ := h
  simpa using hd.1 j

theorem edge_rev (x y : V n M) (e : ℤ) (h : Edge z s K D r j x y e) :
    Edge z s K D r j y x (-e) := by
  obtain ⟨hx,hy,d,hd,rfl⟩ := h
  exact ⟨hy,hx,-d,reverse hd,rfl⟩

theorem quiet_of_near {b : Tape n M N J (K+D)} {v : Fin J → V n M}
    (h : ∀ t l, near (M^2) (v t l) (pnt s b t l) (2/(M:ℝ)))
    (hf : ∀ t q, ‖F z (idx b t) (v t) (shift b t) q‖ ≤ r + K*(8+cost n))
    (hr : 2^n*(r+K*(8+cost n)+2*cost n) ≤ (R:ℝ)) : Quiet s R b z := by
  intro u
  rw [measure_probe,norm_mul,norm_pow,show ‖(2:ℂ)‖ = 2 by norm_num]
  apply le_trans _ hr
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hh := close_sum z (idx b u.1) (shift b u.1) u.2 (by positivity) (h u.1)
  rw [norm_sub_rev,show M * (cost n * (2/(M:ℝ))) = 2*cost n by
    have hm : (M:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
    field_simp] at hh
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add hh (hf u.1 u.2)).trans
    (le_of_eq (add_comm ..)))

end Katznelson.FiniteRotation.Table
end
