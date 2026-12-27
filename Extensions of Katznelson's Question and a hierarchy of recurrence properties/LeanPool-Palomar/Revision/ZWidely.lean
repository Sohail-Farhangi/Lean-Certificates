module
public import Revision.ZRespect

/-! Eventually vanishing conditional self-correlations supply infinitely many conditionally orthogonal copies. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.ZeroMean
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
variable {R : Type} [CommRing R] [Algebra ℝ R] {φ : State R} {Y : Base φ} {H : Acts R}
variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable {H' : Acts R} {g : Sym R}
theorem widely (h : Respect Y g) {z : R}
    (ho : ∀ᶠ n : ℤ in atTop, Y.e ((g^n) z * z) = 0) :
    ∃ b : ℕ → ℤ, ∀ i j, i ≠ j → Y.e ((g^(b i)) z * (g^(b j)) z) = 0 := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 (ho.and (eventually_gt_atTop 0))
  let b (n : ℕ) := n*k
  have ht (i j : ℕ) (hij : j < i) : Y.e ((g^(b i)) z * (g^(b j)) z) = 0 := by
    have hl : k ≤ b i - b j := by
      have hpos := (hk k le_rfl).2
      unfold b
      rw [← sub_mul]
      exact le_mul_of_one_le_left hpos.le (by omega)
    have hc := congrArg (g^(b j)) (hk _ hl).1
    rw [(h.zpow _).eqv,map_mul,map_zero] at hc
    have e : (g^(b j)) ((g^(b i - b j)) z) = (g^(b i)) z := by
      change (g^(b j) * g^(b i - b j)) z = _
      rw [← zpow_add,add_sub_cancel]
    rwa [e] at hc
  refine ⟨b,fun i j hij => ?_⟩
  rcases lt_or_gt_of_ne hij with h'|h'
  · rw [mul_comm]; exact ht _ _ h'
  exact ht _ _ h'

end Katznelson.Lifting.Averaging.ZeroMean
end
