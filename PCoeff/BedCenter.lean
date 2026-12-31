module

public import PCoeff.BedPattern

/-! # Every prescribed finite central block occurs at arbitrarily late times -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open PMix.Schedule Finset Real
open scoped Classical
namespace Beds
variable {L D : ℕ → ℕ} {C : ℕ} {δ : ℝ} {R : Set (ℕ × ℕ)} {q p : ℕ × ℕ} {i j m n : ℕ}

variable {β : Type} {Q : ℕ → ℕ} (b : β) (Y : ℤ → β)


def center (Q D : ℕ → ℕ) (i : ℕ) := D i / 2 + Q i

variable (T : Layout (length Q) δ C D R)
include T

theorem first_target (hj : D i / 2 ≤ j) (hj' : j < D i / 2 + 2*Q i) :
    insertions b Y Q D R j = some (Y ((j:ℤ)-center Q D i)) := by
  have ha : start D (i,0) = D i / 2 := by simp [start]
  have hr : OnRun (length Q) D R (i,0) j :=
    ⟨T.served i,ha.symm ▸ hj,by rw [ha]; exact hj'⟩
  unfold insertions
  rw [at_of_run T _ hr,ha]
  simp only [pattern,ite_true,center,Nat.cast_add,Nat.cast_sub hj,sub_add_eq_sub_sub]

theorem goes : Tendsto Q atTop atTop := by
  refine tendsto_atTop.2 (fun n ↦ ?_)
  filter_upwards [eventually_ge_atTop (2*n)] with i hi
  have hh := high T.positive T.growth i
  unfold length at hh
  omega

theorem goes_center : Tendsto (center Q D) atTop atTop :=
  tendsto_atTop_mono (fun _ ↦ Nat.le_add_left _ _) (goes T)

theorem centered (t : ℤ) :
    ∀ᶠ i : ℕ in atTop, insertions b Y Q D R (((center Q D i : ℤ)+t).toNat) = some (Y t) := by
  filter_upwards [(goes T).eventually (eventually_ge_atTop (t.natAbs+1))] with i hi
  have h : center Q D i = D i / 2 + Q i := rfl
  rw [first_target b Y T (i:=i) (by omega) (by omega)]
  congr 2
  omega

end Beds

end PMix.Fixed
