module
public import Katznelson.ListOrder

/-! The translation of an interval costs two intervals of the same length less than one block. This is uniform in the starting integer and in the cutoff. -/
@[expose] public section
noncomputable section
namespace Katznelson.Refresh
open Finset Routing Palette Lists
open scoped ENNReal

open Limit
variable {A : Fleet} {t : ℕ}

variable {d m : ℕ} {g : ℤ → ℝ} {B ε : ℝ}

theorem block_abs (hb : ∀ j, |g j| ≤ B) (l : ℕ) (a : ℤ) :
    |block l g a| ≤ l*B := by
  unfold block
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa using sum_le_sum (s:=range l) (fun j _ => hb (j+a))

theorem chunk_bounds (he : ∀ a : ℤ, |chunk d g (d*a)| ≤ ε)
    (hm : 0 < m) (a : ℤ) : |chunk (m*d) g (d*a)| ≤ ε := by
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  rw [subblocks]
  apply E_bound
  intro i
  rw [show (i.val:ℤ)*d + d*a = d*(i.val+a) by ring]
  exact he _

theorem unaligned (hd : 0 < d) (he : ∀ a : ℤ, |chunk d g (d*a)| ≤ ε)
    (hb : ∀ j, |g j| ≤ B) (hm : 0 < m) (a : ℤ) :
    |chunk (m*d) g a| ≤ ε + 2*B/m := by
  obtain ⟨b,k,hk,rfl⟩ := Routing.aligned hd a
  have ha := chunk_bounds he hm b
  have hn : 0 < ((m*d:ℕ):ℝ) := by positivity
  rw [chunk,abs_div,abs_of_pos hn,div_le_iff₀ hn] at ha ⊢
  have hh := block_add k (m*d) g (d*b)
  rw [add_comm k,block_add] at hh
  have hl := abs_le.mp (block_abs hb k (d*b))
  have hr := abs_le.mp (block_abs hb k ((↑(m*d:ℕ):ℤ)+d*b))
  have hu : (k:ℝ)*B ≤ d*B :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) ((abs_nonneg _).trans (hb 0))
  have hm' : 2*B/m*((m*d:ℕ):ℝ) = 2*(d*B) := by
    rw [Nat.cast_mul,← mul_assoc,div_mul_cancel₀ _ (by positivity : (m:ℝ) ≠ 0)]
    ring
  rw [add_mul,hm',abs_le]
  obtain ⟨h₁,h₂⟩ := abs_le.mp ha
  constructor <;> linarith

end Katznelson.Refresh
end
