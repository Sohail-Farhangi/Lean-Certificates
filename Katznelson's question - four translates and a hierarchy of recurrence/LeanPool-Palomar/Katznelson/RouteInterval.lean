module
public import Katznelson.RouteUpper

/-! Any interval of length d, at any integer, lies inside two consecutive aligned d-blocks. -/
@[expose] public section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

open Limit

theorem aligned {d : ℕ} (hd : 0 < d) (a : ℤ) :
    ∃ b : ℤ, ∃ j : ℕ, j < d ∧ a = j + d*b := by
  have h₁ := Int.emod_nonneg a (show (d:ℤ) ≠ 0 by omega)
  have h₂ := Int.emod_lt_of_pos a (show 0 < (d:ℤ) by omega)
  exact ⟨a/d,(a%d).toNat,by omega,by rw [Int.toNat_of_nonneg h₁,Int.emod_add_mul_ediv]⟩

theorem partition {d k : ℕ} (hk : k ≤ d) (f : ℤ → ℝ) (a : ℤ) :
    block (d+d) f a = block k f a + block d f (k+a) + block (d-k) f ((↑(k+d):ℤ)+a) := by
  rw [show d+d = k+d+(d-k) by omega,block_add,block_add]

theorem two_tiles {d : ℕ} {r : ℝ} {f : ℤ → ℝ} (hd : 0 < d) (hp : ∀ x, 0 ≤ f x)
    (h : ∀ b : ℤ, block d f (d*b) ≤ r) (a : ℤ) : block d f a ≤ r+r := by
  obtain ⟨b,k,hk,rfl⟩ := aligned hd a
  have hn (n : ℕ) (z : ℤ) : 0 ≤ block n f z := sum_nonneg (fun _ _ => hp _)
  have he : block (d+d) f (d*b) ≤ r+r := by
    rw [block_add,show (d:ℤ)+d*b = d*(1+b) by ring]
    exact add_le_add (h b) (h (1+b))
  rw [partition hk.le] at he
  exact (le_add_of_nonneg_left (hn k _)).trans ((le_add_of_nonneg_right (hn (d-k) _)).trans he)

end Katznelson.Routing
end
