module
public import Katznelson.Photos

@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation.Table
open Finset Classical

variable {n M N : ℕ} {s : Rates n}
  {d : ℕ → Shift n} {v : ℕ → V n M}

theorem recorded (hm : 0 < M) (h : ∀ j < N, Move s (v j) (v (j+1)) (d j)) :
    ∃ (x : Fin M → Photo n M) (a : Fin N → Instruction n M),
      (∀ t, decode (a t).1 = d t) ∧
        ∀ j ≤ N, ∀ l, near (M^2) (v j l) (run s x a j l) (err M j) := by
  choose x hx using fun l => take hm (v 0 l)
  choose r hr using fun t : Fin N => (h t t.isLt).2
  choose u hu using fun t : Fin N => take hm (v (t.val+1) (r t))
  choose b hb using fun t : Fin N => encode (h t t.isLt).1
  let a (t : Fin N) : Instruction n M := (b t,r t,u t)
  refine ⟨x,a,hb,?_⟩
  intro j hj l
  induction j with
  | zero => exact (hx l).mono (err_low ..)
  | succ j ih =>
    let t : Fin N := ⟨j,hj⟩
    rw [run,dite_eq_left (show j < N from hj),play]
    change near _ _ (if r t = l then view (u t) else change s (decode (b t)) (run s x a j l)) _
    by_cases hl : r t = l
    · subst l
      rw [ite_eq_left rfl]
      exact (hu t).mono (err_low ..)
    rw [ite_eq_right hl,hb,err_next]
    exact (hr t l (Ne.symm hl)).trans ((ih (by omega)).push s (d t))

theorem reading {a : Fin N → Instruction n M} {l : Fin M} {j : Fin n}
    {e : ℕ → ℤ} (h : ∀ t : Fin N, decode (a t).1 j = e t)
    (hl : l ∈ free a) (x : Fin M → Photo n M) (s : Rates n)
    (t : ℕ) (ht : t ≤ N) :
    (run s x a t l).1 j = (view (x l)).1 j + (drift e t:ℤ) := by
  induction t with
  | zero => simp [run]
  | succ t ih =>
    let i : Fin N := ⟨t,ht⟩
    have hl' : (a i).2.1 ≠ l :=
      fun he => (mem_sdiff.mp hl).2 (mem_image.mpr ⟨i,mem_univ _,he⟩)
    rw [run,dite_eq_left (show t < N from ht),play,ite_eq_right hl']
    change (run s x a t l).1 j + (decode (a i).1 j : ℝ) = _
    rw [ih (by omega),drift_succ,h,Int.cast_add,add_assoc]

end Katznelson.FiniteRotation.Table
end
