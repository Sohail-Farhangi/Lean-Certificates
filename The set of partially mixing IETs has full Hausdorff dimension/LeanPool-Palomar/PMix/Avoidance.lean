module

public import PMix.Capacity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Push

/-! # Avoiding all bad windows at once (§6.4)
Reserve the charge for every unfinished failure. All old charges decrease in
total, while the extra capacity pays for failures starting at this vertex.
No independence at overlapping windows is required.
-/
@[expose] public section
noncomputable section
open Finset
namespace PMix.Tree

variable {A : Type*} [Fintype A]

structure Avoidance (A : Type*) [Fintype A] where
  W : List A → ℝ
  W_nil : W [] = 1
  nonneg : ∀ w, 0 ≤ W w
  bad : ℕ → List A → Prop

namespace Avoidance
variable (D : Avoidance A)

open scoped Classical in
def future (j : ℕ) (w : List A) : ℕ → ℝ
  | 0 => if D.bad j w then D.W w else 0
  | n+1 => ∑ a : A, future j (w ++ [a]) n

def reserve (N : ℕ) (w : List A) : ℝ :=
  ∑ j ∈ range w.length, ∑ l ∈ range (N+1), D.future j w l

def Safe (w : List A) : Prop := ∀ j < w.length, ¬ D.bad j w

open scoped Classical in
def capacity (w : List A) : ℝ := if D.Safe w then D.W w else 0

/-- At any starting point, the extra weight on splitting pays for all
failures which start there and end within the next N+1 letters. -/
def Budget : Prop :=
  ∀ (w : List A) (N : ℕ),
    D.W w + ∑ l ∈ range (N+1), D.future w.length w (l+1) ≤
      ∑ a : A, D.W (w ++ [a])

theorem future_nonneg (j : ℕ) (w : List A) (r : ℕ) : 0 ≤ D.future j w r := by
  induction r generalizing w with
  | zero =>
    rw [future]
    split
    · exact D.nonneg w
    · exact le_rfl
  | succ r ih => rw [future]; exact sum_nonneg fun _ _ ↦ ih _

theorem cap_nonneg (w : List A) : 0 ≤ D.capacity w := by
  rw [capacity]
  split
  · exact D.nonneg w
  · exact le_rfl

theorem credit_le_cap (w : List A) (N : ℕ) :
    D.W w - D.reserve N w ≤ D.capacity w := by
  have h (j) : 0 ≤ ∑ l ∈ range (N+1), D.future j w l :=
    sum_nonneg fun l _ ↦ D.future_nonneg j w l
  rw [capacity]
  split
  · exact sub_le_self _ (sum_nonneg fun j _ ↦ h j)
  next hbad =>
    rw [sub_nonpos]
    unfold Safe at hbad
    push Not at hbad
    obtain ⟨j,hj,hb⟩ := hbad
    have hzero : D.future j w 0 = D.W w := by simp [future, hb]
    rw [← hzero]
    exact (single_le_sum (f := D.future j w) (fun i _ ↦ D.future_nonneg j w i)
      (mem_range.mpr (Nat.zero_lt_succ N))).trans
      (single_le_sum (f := fun k ↦ ∑ l ∈ range (N+1), D.future k w l)
        (fun k _ ↦ h k) (mem_range.mpr hj))

theorem reserve_step (w : List A) (N : ℕ) :
    ∑ a : A, D.reserve N (w ++ [a]) ≤
    D.reserve (N+1) w + ∑ l ∈ range (N+1), D.future w.length w (l+1) := by
  simp only [reserve, List.length_append, List.length_cons, List.length_nil, zero_add]
  rw [sum_comm]
  have h (j : ℕ) :
      ∑ a : A, ∑ l ∈ range (N+1), D.future j (w ++ [a]) l =
        ∑ l ∈ range (N+1), D.future j w (l+1) := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ ↦ by rw [future]
  simp_rw [h]
  rw [sum_range_succ]
  gcongr with j
  rw [sum_range_succ' (D.future j w) (N+1)]
  exact le_add_of_nonneg_right (D.future_nonneg j w 0)

theorem credit_step (h : D.Budget) (w : List A) (N : ℕ) :
    D.W w - D.reserve (N+1) w ≤
      ∑ a : A, (D.W (w ++ [a]) - D.reserve N (w ++ [a])) := by
  rw [sum_sub_distrib]
  linarith only [D.reserve_step w N, h w N]


theorem cut_bound_aux (h : D.Budget) {w : List A} {c : ℝ}
    (hc : CutCost D.capacity w c) :
    ∃ m : ℕ, ∀ N ≥ m, D.W w - D.reserve N w ≤ c := by
  induction hc with
  | here w => exact ⟨0, fun N _ ↦ D.credit_le_cap w N⟩
  | split w c _ ih =>
    choose f hf using ih
    refine ⟨univ.sup f + 1, ?_⟩
    rintro (_ | N) hN
    · omega
    refine (D.credit_step h w N).trans (sum_le_sum fun a ha ↦ hf a N ?_)
    exact (le_sup ha).trans (Nat.le_of_succ_le_succ hN)

theorem cut_bound (h : D.Budget) (c : ℝ) (hc : CutCost D.capacity [] c) : 1 ≤ c := by
  obtain ⟨m,hm⟩ := D.cut_bound_aux h hc
  simpa [reserve, D.W_nil] using hm m le_rfl

def unitFlow (h : D.Budget) : UnitFlow D.capacity :=
  unitFlowOfCuts D.cap_nonneg (D.cut_bound h)

end Avoidance
end PMix.Tree
