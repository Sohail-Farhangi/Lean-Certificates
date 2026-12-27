module
public import Revision.Reversal
public import Revision.DualPhase

/-! The exact order of the central element in Sections 11 and 17. -/
@[expose] public section
noncomputable section
namespace Katznelson.CentralShift
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Tower Spin
open scoped Matrix.Norms.L2Operator

variable {p : ℕ} [NeZero p]

theorem centre_div {k : ℕ} (h : (centre p)^k = 1) : p ∣ k := by
  apply (primitive (m:=p)).dvd_of_pow_eq_one
  have ht := congrArg Subtype.val h
  rw [SubmonoidClass.coe_pow] at ht
  change (ch 1 (root p) • (1 : Mat p))^k = 1 at ht
  rw [smul_pow,one_pow] at ht
  simpa using congrArg (fun x : Mat p => x 0 0) ht

theorem pivot_order (p : ℕ) [NeZero p] : orderOf (pivot p) = p*(p+1) := by
  refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one pivot_pow) ?_
  have h := pow_orderOf_eq_one (pivot p)
  apply (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right p)).mul_dvd_of_dvd_of_dvd
  · apply centre_div
    exact (map_pow (MonoidHom.fst _ _) (pivot p) (orderOf (pivot p))).symm.trans (congrArg Prod.fst h)
  apply centre_div
  exact (map_pow (MonoidHom.snd _ _) (pivot p) (orderOf (pivot p))).symm.trans (congrArg Prod.snd h)


end Katznelson.CentralShift
end
