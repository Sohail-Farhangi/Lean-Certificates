module
public import Revision.ZRule

/-! Bessel estimate for a family orthogonal over the base, by expansion of sums of squares. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.ZeroMean
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
variable {R : Type} [CommRing R] [Algebra ℝ R] {φ : State R} {Y : Base φ} {H : Acts R}
variable {ι κ : Type} [Fintype ι] [Fintype κ]
namespace State
variable (φ : State R)
theorem bessel_bound (u : ι → R) (w : ℕ → ι → R)
    (ho : ∀ n m : ℕ, n ≠ m → ∀ i, φ.m (w n i * w m i) = 0)
    (n : ℕ) (t : ℝ) :
    0 ≤ t^2 * (∑ i, φ.m (u i * u i)) -
      (∑ k ∈ Finset.range n, 2*t * ∑ i, φ.m (w k i * u i)) +
      (∑ k ∈ Finset.range n, ∑ i, φ.m (w k i * w k i)) := by
  rw [mul_sum]
  simp only [mul_sum]
  rw [sum_comm (s:=Finset.range n) (t:=univ),sum_comm (s:=Finset.range n) (t:=univ),
    ← sum_sub_distrib,← sum_add_distrib]
  apply sum_nonneg
  intro i _
  let a : R := ∑ k ∈ Finset.range n, w k i
  have ha : φ.m (a*a) = ∑ k ∈ Finset.range n, φ.m (w k i * w k i) := by
    unfold a
    rw [sum_mul_sum,map_sum]
    exact sum_congr rfl fun k hk => by
      rw [map_sum,Finset.sum_eq_single_of_mem k hk (fun m _ h => ho k m h.symm i)]
  have h := φ.nonneg (t • u i - a)
  rw [sub_mul,mul_sub,mul_sub,mul_comm (t • u i) a,map_sub,map_sub,map_sub,smul_mul_assoc,
    mul_smul_comm,mul_smul_comm,map_smul,map_smul,map_smul,ha] at h
  have hb : φ.m (a*u i) = ∑ k ∈ Finset.range n, φ.m (w k i * u i) := by
    unfold a
    rw [sum_mul,map_sum]
  simp only [hb,smul_eq_mul] at h
  rw [← mul_sum]
  linarith
end State

end Katznelson.Lifting.Averaging.ZeroMean
end
