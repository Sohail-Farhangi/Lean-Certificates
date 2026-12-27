module
public import Katznelson.Hamming

/-! Sparse boundary points for binary digits. Among L even offsets at most
one is within a guard unit of the division boundary, for each fixed input. -/
@[expose] public section
noncomputable section
namespace Katznelson.Correspondence.Kriz
open Finset
open Set Filter Topology Function
open TopologicalSpace

def unsafeAt (B r : ℤ) {L : ℕ} (j : Fin L) : Prop :=
  (r + 2*(j.val:ℤ) + 1) % B < 2

instance (B r : ℤ) {L : ℕ} (j : Fin L) : Decidable (unsafeAt B r j) :=
  by unfold unsafeAt; infer_instance

theorem unique_bad {L : ℕ} (r : ℤ) {j k : Fin L}
    (hj : unsafeAt (2*L) r j) (hk : unsafeAt (2*L) r k) : j = k := by
  let B := 2*(L:ℤ)
  have hB : 0 < B := by have := j.isLt; dsimp [B]; omega
  let f (a : Fin L) := r + 2*(a.val:ℤ)+1
  have e (a : Fin L) : f a % B + B * (f a / B) = f a := Int.emod_add_mul_ediv _ _
  have hv (a : Fin L) : 0 ≤ f a % B := Int.emod_nonneg _ hB.ne'
  change f j % B < 2 at hj
  change f k % B < 2 at hk
  have h := e j
  have g := e k
  have small : -B+2 ≤ f j - f k ∧ f j - f k ≤ B-2 := by dsimp [B,f]; omega
  have q : f j / B = f k / B := by
    rcases lt_trichotomy (f j / B) (f k / B) with hq|hq|hq
    · have := mul_le_mul_of_nonneg_left (show f j / B + 1 ≤ f k / B by omega) hB.le
      linarith [hv j,hv k]
    · exact hq
    · have := mul_le_mul_of_nonneg_left (show f k / B + 1 ≤ f j / B by omega) hB.le
      linarith [hv j,hv k]
  rw [q] at h
  have h' := hv j
  have g' := hv k
  dsimp [f] at *
  exact Fin.ext (by omega)

end Katznelson.Correspondence.Kriz
end
