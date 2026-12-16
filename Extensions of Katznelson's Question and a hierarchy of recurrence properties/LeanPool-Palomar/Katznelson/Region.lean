module
public import Katznelson.TableCells

@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation.Table
open Finset Classical

variable {n M P : ℕ} [NeZero M] {s : Rates n}

inductive Path (s : Rates n) : ℕ → V n M → V n M → Prop
  | here (x : V n M) : Path s 0 x x
  | cons {k : ℕ} {x y z : V n M} {d : Shift n} :
      Move s x y d → Path s k y z → Path s (k+1) x z

variable {z : Paint n M P} {i j : Fin n} {x y : V n M}

def Bad (z : Paint n M P) (D : ℕ) (r : ℝ) (i : Fin n) (x : V n M) :=
    ∃ t : Shift n, bounded D t ∧ ∑ q, ‖F z i x t q‖^2 ≤ r^2

def Region (z : Paint n M P) (s : Rates n) (K D : ℕ) (r : ℝ)
    (j : Fin n) (x : V n M) :=
  ∃ i : Fin n, j ≤ i ∧ ∃ k ≤ K, ∃ y, Path s k x y ∧ Bad z D r i y

theorem walk_cost {k D : ℕ} {r : ℝ} (hr : 0 ≤ r) (h : Path s k x y)
    (hb : Bad z D r i y) : ∃ t : Shift n, bounded (k+D) t ∧
      ∀ q, ‖F z i x t q‖ ≤ r + k*(8+cost n) := by
  induction h with
  | here x =>
    obtain ⟨t,ht,hs⟩ := hb
    refine ⟨t,by simpa using ht,fun q => ?_⟩
    have hh := (single_le_sum (f := fun q => ‖F z i x t q‖^2)
      (fun _ _ => sq_nonneg _) (mem_univ q)).trans hs
    simp only [Nat.cast_zero,zero_mul,add_zero]
    nlinarith [norm_nonneg (F z i x t q)]
  | @cons k x y v d hm _ ih =>
    obtain ⟨t,ht,hs⟩ := ih hb
    refine ⟨d+t,fun j => ?_,fun q => ?_⟩
    · have hh := add_le_add (hm.1 j) (ht j)
      exact (abs_add_le _ _).trans (hh.trans (by omega))
    have hh := move_sum z i t q hm
    rw [norm_sub_rev] at hh
    have he := (norm_le_norm_sub_add _ _).trans (add_le_add hh (hs q))
    rw [norm_mul,phase_unit,one_mul] at he
    push_cast
    linarith

theorem regional {K D : ℕ} {r : ℝ} (hr : 0 ≤ r) (h : Region z s K D r j x) :
    ∃ i : Fin n, j ≤ i ∧ ∃ t : Shift n, bounded (K+D) t ∧
      ∀ q, ‖F z i x t q‖ ≤ r + K*(8+cost n) := by
  obtain ⟨u,hu,k,hk,y,hp,hy⟩ := h
  obtain ⟨t,ht,hs⟩ := walk_cost hr hp hy
  have hc := cost_pos n
  exact ⟨u,hu,t,fun a => (ht a).trans (by omega),fun q =>
    (hs q).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (by exact_mod_cast hk) (by positivity)))⟩

end Katznelson.FiniteRotation.Table
end
