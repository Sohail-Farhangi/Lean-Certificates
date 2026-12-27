module
public import Revision.YDCount
public import Revision.APRun

/-! Passing from the count to a lower bound on the ordinary limiting average. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.FinitePattern
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open Polynomial

open Weight
theorem mean_bound {f : ℤ → ℝ} (hf : ∀ i, 0 ≤ f i) {b : ℤ} {δ : ℝ} {L : ℕ}
    (h : ∀ n : ℤ, ∃ k : ℕ, 0 < k ∧ k ≤ L ∧ δ ≤ f (b+k*n))
    {m n : ℕ} (hm : 0 < m) (hn : n+1 = width b L * m) :
    δ ≤ (L:ℝ) * width b L * (block n).avg f := by
  have ht := count hf h hm
  rw [← hn] at ht
  have he : (block n).avg f = ((n:ℝ)+1)⁻¹ * ∑ i : Fin (n+1), f ((i.val:ℤ)+1) := by
    rw [Finset.mul_sum]
    rfl
  have hn' : (n:ℝ)+1 = (width b L:ℝ)*m := by exact_mod_cast hn
  rw [he]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < m by positivity)
  refine ht.trans_eq ?_
  rw [hn']
  have hw : (0:ℝ) < width b L := by unfold width stretch; positivity
  field_simp

theorem mean {f : ℤ → ℝ} (hf : ∀ i, 0 ≤ f i) {b : ℤ} {δ : ℝ} {L : ℕ} (hd : 0 < δ)
    (h : ∀ n : ℤ, ∃ k : ℕ, 0 < k ∧ k ≤ L ∧ δ ≤ f (b+k*n))
    {c : ℝ} (ht : Tendsto (fun n => (block n).avg f) atTop (𝓝 c)) : 0 < c := by
  let u : ℕ → ℕ := fun m => width b L * (m+1) - 1
  have hw : 1 ≤ width b L := by unfold width stretch; exact Nat.mul_pos (by omega) (by omega)
  have hu (m : ℕ) : m+1 ≤ width b L * (m+1) := Nat.le_mul_of_pos_left _ hw
  have hv : Tendsto u atTop atTop := tendsto_atTop_mono (fun m => show m ≤ u m by
    have := hu m; unfold u; omega) tendsto_id
  have hp : 0 < (L:ℝ) * width b L * c := hd.trans_le
    (ge_of_tendsto' ((ht.comp hv).const_mul _) fun m =>
      mean_bound (m:=m+1) hf h (Nat.succ_pos m) (by have := hu m; unfold u; omega))
  exact pos_of_mul_pos_right hp (by positivity)


end Katznelson.Lifting.Averaging.FinitePattern
end
