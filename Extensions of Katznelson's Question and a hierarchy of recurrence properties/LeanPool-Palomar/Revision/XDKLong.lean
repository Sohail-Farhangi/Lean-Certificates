module
public import Revision.XDKMean

/-! Converting a bounded dilation return into positive mean along a fixed run of initial intervals. -/
@[expose] public section
noncomputable section
namespace Katznelson.Steps.Bands
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace ComplexConjugate
open Lifting.Averaging Lifting.Averaging.Walsh Lifting.Averaging.Weight

open FinitePattern
def initial (L : ℕ) : Run where
  m i := width 0 L * (i+1) - 1
  left _ := 0
  large i := by
    have hw : 1 ≤ width 0 L := by unfold width stretch; exact Nat.mul_pos (by omega) (by omega)
    have := Nat.le_mul_of_pos_left (i+1) hw
    omega
theorem initial_avg (L i : ℕ) (f : ℤ → ℝ) :
    ((initial L).atI i).avg f = (block ((initial L).m i)).avg f := by
  rw [Run.atI, Clock.shift_avg]; simp [initial]

theorem positive {f : ℤ → ℝ} (hb : Bnd f) (hf : ∀ i, 0 ≤ f i)
    {δ : ℝ} {L : ℕ} (hd : 0 < δ)
    (h : ∀ n : ℤ, ∃ k : ℕ, 0 < k ∧ k ≤ L ∧ δ ≤ f (k*n)) :
    0 < (law (initial L)).E f := by
  have h' : ∀ n : ℤ, ∃ k : ℕ, 0 < k ∧ k ≤ L ∧ δ ≤ f (0+k*n) := by simpa using h
  have hh : 0 < (L:ℝ) * width 0 L * (law (initial L)).E f := by
    apply hd.trans_le
    refine ge_of_tendsto' ((trend (initial L) hb).const_mul _) fun i => ?_
    rw [initial_avg]
    exact mean_bound hf h' (Nat.succ_pos i) (Nat.sub_add_cancel (by
      have hw : 1 ≤ width 0 L := by unfold width stretch; exact Nat.mul_pos (by omega) (by omega)
      exact Nat.mul_pos hw (Nat.succ_pos _)))
  exact pos_of_mul_pos_right hh (by positivity)

theorem compare {f g : ℤ → ℝ} (L : ℕ) (hf : Bnd f) (hg : Bnd g)
    (h : ∀ i : ℕ, 0 < i → f i ≤ g i) :
    (law (initial L)).E f ≤ (law (initial L)).E g := by
  apply le_of_tendsto_of_tendsto (trend _ hf) (trend _ hg)
  refine Eventually.of_forall fun i => ?_
  dsimp only
  rw [initial_avg,initial_avg]
  apply Weight.monotone
  intro j
  have hu := h (j.val+1) (Nat.succ_pos _)
  rw [Nat.cast_succ] at hu
  exact hu

end Katznelson.Steps.Bands
end
