module
public import Covers.Ray

/-! At a finite cutoff every signed power recomputes only a finite prefix, retaining the same terminal state. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven.Loom
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Eleven

variable (S : Loom)

theorem ray_zpow (N : ℕ) (a : Deck) (j : ℤ) :
    S.ray N (j • a) = S.ray N a ^ j := by
  cases j with
  | ofNat n => simpa using S.ray_pow N a n
  | negSucc n =>
    rw [Int.negSucc_eq,← Nat.cast_succ,neg_smul,zpow_neg,zpow_natCast]
    apply eq_inv_of_mul_eq_one_left
    rw [← S.ray_pow,← S.ray_add]
    simp only [natCast_zsmul,neg_add_cancel]
    exact (S.ray_eq (a:=0) (n:=N) (fun _ _ => rfl)).trans (S.turn_zero _)

theorem prefix_value (N : ℕ) (a : Deck) (x : S.Space) (j : ℤ) :
    S.st ((S.ray N a ^ j).home x) 0 =
      S.go N 0 (cut N (j • a) + S.inp x,S.st x) := by
  rw [← S.ray_zpow]
  change S.go (N-0) 0 _ = _
  rfl

end Katznelson.Eleven.Loom
end
