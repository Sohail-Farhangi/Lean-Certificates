module
public import Katznelson.Chain

/-! Only now forget the direction of each step. -/
@[expose] public section
noncomputable section
namespace Katznelson.Tower
open FiniteRotation Spin
namespace Chain
variable (C : Chain)

open Filter Topology

def chosen : Set ℕ := {r | ∃ k : ℕ, ∃ s ∈ (C.E k).V.S, s.natAbs = r}
theorem zero_out : 0 ∉ C.chosen := by
  rintro ⟨k,s,hs,h⟩
  exact ((C.E k).V.legal s hs).1 (by omega)

theorem divides (r : ℕ) (hr : r ∈ C.chosen) : 4 ∣ r := by
  obtain ⟨k,s,hs,rfl⟩ := hr
  have hd := ((C.E k).V.legal s hs).2.1
  have he := C.nested (Nat.zero_le k)
  rw [C.base] at he
  apply dvd_trans (show 4 ∣ (C.A k).T from he)
  simpa using Int.natAbs_dvd_natAbs.mpr hd

theorem small_above (j : ℕ) {η : ℝ} (hη : 0 < η) : ∃ k : ℕ, j ≤ k ∧ C.err k < η :=
  ((eventually_ge_atTop j).and (C.small.eventually (gt_mem_nhds hη))).exists

theorem bohr : Bohr C.chosen := by
  intro d _ ε hε x
  obtain ⟨k,hk,he⟩ := C.small_above d hε
  let y : Target k := fun i => if hi : i.val < d then x ⟨i.val,hi⟩ else 0
  obtain ⟨s,hs,ht⟩ := (C.E k).V.tests y
  have hr : s.natAbs ∈ C.chosen := ⟨k,s,hs,rfl⟩
  refine ⟨s.natAbs,hr,Nat.pos_of_ne_zero (by rintro h; rw [h] at hr; exact C.zero_out hr),
    fun i => ?_⟩
  have hh : ‖s • x i‖ < ε := by
    apply lt_of_lt_of_le _ ((C.cost_le k).trans he.le)
    simpa [y,cost] using ht (i.castLE hk)
  rw [← natCast_zsmul]
  rcases le_or_gt 0 s with h|h
  · rwa [Int.natAbs_of_nonneg h]
  rwa [show (s.natAbs:ℤ) = -s by omega,neg_smul,norm_neg]

end Chain

end Katznelson.Tower
end
