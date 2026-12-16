module
public import Katznelson.MeterMain

/-! End of the finite rotation argument. The proof works for all
orders ≥ 2, without the power-of-two restriction. -/
@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation
open Finset

theorem supply {m : ℕ} (κ : ℝ) (O : Outer m κ) : Supply O := by
  have hν := O.S.hn
  obtain ⟨r,hr⟩ := exists_nat_gt (2/O.S.ν)
  have hr' : 0 < r := by exact_mod_cast (show (0:ℝ) < r from lt_trans (by positivity) hr)
  obtain ⟨b,hb⟩ := exists_nat_gt ((r:ℝ)*O.S.P/O.S.ν)
  obtain ⟨a,ha⟩ := exists_nat_gt Real.pi
  refine ⟨r,6+r+a+b,fun n M s hn hM hnM _ => ?_⟩
  have h₀ : 6 ≤ M := by omega
  have hπ : Real.pi ≤ M := ha.le.trans (Nat.cast_le.mpr (by omega))
  have ht : (r:ℝ)*O.S.P ≤ O.S.ν*M := by
    rw [mul_comm O.S.ν]
    exact (div_le_iff₀ hν).mp (hb.le.trans (Nat.cast_le.mpr (by omega)))
  obtain ⟨A⟩ := Moduli.exists_moduli h₀ hnM
  let : NeZero n := ⟨hn.ne'⟩
  exact ⟨⟨A.rows hπ s,A.W,inferInstance,A.w,A.meter O hr' ((div_lt_iff₀ hν).mp hr).le
    ht (by omega) (by nlinarith),inferInstance,A.cyclic,A.big⟩⟩

/-- Finite rotation variant of Lemma 6.1. The quaternion convention is left complex multiplication. -/
theorem finite_rotations {m d : ℕ} (hm : 2 ≤ m) {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    FiniteInput m d η δ := input_of_available (of_supply hm supply) hη hδ

end Katznelson.FiniteRotation
end
