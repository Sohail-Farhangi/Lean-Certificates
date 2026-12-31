module

public import PCoeff.TrapExp

/-! # Order of choices for summable error estimates -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Incidence
open Metric Radial
open scoped Classical
variable {k : ℕ} {x y z v w : Space k} {f g : Space k →L[ℝ] ℝ}
  {a b c d r s t u C D K L M R S U V ε : ℝ}
  {μ ν : Measure (Space k)} {E F X Y : Set (Space k)}

variable {B : Kernel k}

variable {i j m n : ℕ}

variable {P G H : Kernel k} {δ : ℝ}

open Real
variable {T U₀ W : ℝ} {J : ℕ}


structure Schedule (C L T : ℝ) (J n : ℕ) : Prop where
  pos : 0 < n
  fast : C + 4 ≤ rate J / 8
  match_rate : T / 2 = rate J * L + 4
  delay : T / 2 ≤ rate J * n

theorem prepare (hC : 0 < C) (hL : 0 < L) :
    ∃ T : ℝ, 0 < T ∧ ∃ J N : ℕ, ∀ n ≥ N, 24*(L/n) ≤ 1 ∧ Schedule C L T J n := by
  obtain ⟨J,hJ⟩ := choose_rate C
  have ha : 0 < rate J := by linarith only [hC,hJ]
  let T := 2*(rate J*L+4)
  have ht : 0 < T := by unfold T; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (max (24*L) (T/2 / rate J))
  refine ⟨T,ht,J,N,fun n hn ↦ ?_⟩
  have h := hN.trans_le (Nat.cast_le.mpr hn)
  have hl := (le_max_left ..).trans_lt h
  have hp : 0 < (n:ℝ) := lt_trans (by positivity) hl
  refine ⟨?_,Nat.cast_pos.mp hp,hJ,by unfold T; ring,?_⟩
  · rw [← mul_div_assoc,div_le_iff₀ hp,one_mul]
    exact hl.le
  rw [mul_comm (rate J)]
  exact (div_lt_iff₀ ha).mp ((le_max_right ..).trans_lt h) |>.le

end Incidence

end PMix.Fixed
