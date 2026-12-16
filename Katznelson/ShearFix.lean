module
public import Katznelson.ShearGroup

@[expose] public section
noncomputable section
namespace Katznelson.Steps.Skew
open Function Set Filter Topology

variable {k : ℕ}

def Vanish (x : V k) (i : ℕ) := ∀ j : Fin k, j.val < i → x j = 0

theorem shear_unchanged {x : V k} {i : ℕ} (h : Vanish x i) (j : Fin k) (hj : j.val ≤ i) :
    A 1 x j = x j := by
  rw [A_one,shear]
  split
  · rw [h ⟨j.val-1,by omega⟩ (by change j.val-1 < i; omega),add_zero]
  · rw [add_zero]

theorem A_unchanged {x : V k} {i : ℕ} (h : Vanish x i) (m : ℤ) :
    ∀ j : Fin k, j.val ≤ i → A m x j = x j := by
  induction m using Int.induction_on with
  | zero => simp
  | succ m ih =>
    intro j hj
    have hh : Vanish (A m x) i := fun l hl => (ih l hl.le).trans (h l hl)
    rw [add_comm,A_add,shear_unchanged hh j hj,ih _ hj]
  | pred m ih =>
    have he : A 1 (A (-(m:ℤ)-1) x) = A (-(m:ℤ)) x := by
      rw [← A_add,show 1+(-(m:ℤ)-1) = -(m:ℤ) by ring]
    intro j hj
    obtain ⟨j,hj'⟩ := j
    change j ≤ i at hj
    induction j with
    | zero =>
      have h0 := congrFun he ⟨0,hj'⟩
      simp only [A_one,shear,lt_self_iff_false,↓reduceDIte,add_zero] at h0
      exact h0.trans (ih _ hj)
    | succ j hs =>
      have hv := congrFun he ⟨j+1,hj'⟩
      have hg : j < i := by omega
      rw [A_one,shear,dite_eq_left (Nat.succ_pos j)] at hv
      simp only [Nat.add_sub_cancel,hs (by omega) hg.le,h ⟨j,by omega⟩ hg,add_zero] at hv
      exact hv.trans (ih _ hj)

def low (k i : ℕ) : Subgroup (G k) where
  carrier := {x | x.t = 0 ∧ Vanish x.v i}
  one_mem' := ⟨rfl,fun _ _ => rfl⟩
  mul_mem' := by
    rintro a b ⟨ha,ha'⟩ ⟨hb,hb'⟩
    exact ⟨by simp [ha,hb],fun j hj => by simp [ha,ha' j hj,hb' j hj]⟩
  inv_mem' := by
    rintro a ⟨ha,ha'⟩
    exact ⟨by simp [ha],fun j hj => by simp [ha,ha' j hj]⟩

end Katznelson.Steps.Skew
end
