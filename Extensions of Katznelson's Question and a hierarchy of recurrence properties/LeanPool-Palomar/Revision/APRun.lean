module
public import Revision.APMove

/-! Interval averages over h = 1,...,M; convergence is required uniformly over translates. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
namespace Weight
variable (α β : Weight)

def block (m : ℕ) : Weight where
  I := Fin (m+1)
  finite := inferInstance
  w _ := ((m:ℝ)+1)⁻¹
  t i := (i.val:ℤ)+1
  nn _ := by positivity
  mass := by
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,
      Nat.cast_one,mul_inv_cancel₀ (by positivity)]

def Ordinary {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : ℤ → E) (y : E) :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ m in atTop, ∀ n : ℤ, dist ((block m).avg (fun h => x (n+h))) y ≤ δ

theorem Ordinary.translate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : ℤ → E} {y : E} (h : Ordinary x y) (c : ℤ) :
    Ordinary (fun n => x (n+c)) y := by
  intro δ hd
  filter_upwards [h δ hd] with m hm n
  simp only [add_right_comm n _ c]
  exact hm _

theorem Ordinary.tendsto {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : ℤ → E} {y : E} (h : Ordinary x y) :
    Tendsto (fun m => (block m).avg x) atTop (𝓝 y) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hd
  filter_upwards [h _ (half_pos hd)] with m hm
  simpa using (hm 0).trans_lt (half_lt_self hd)
end Weight

end Katznelson.Lifting.Averaging
end
