module
public import Revision.SmallPatch
public import Revision.BaseRotation

/-! Telescoping a finite train of disjoint pulses. -/
@[expose] public section
noncomputable section
namespace Katznelson.Square
open Finset
open Set TopologicalSpace Filter Topology Function MeasureTheory
open scoped NNReal ENNReal


def pulse (L : ℕ) (α : Torus) (ψ : Torus → ℝ) (c : ℕ → ℝ) (x : Torus) :=
  ∑ i ∈ Finset.range L, c i * ψ (x-i • α)

theorem pulse_cont (L : ℕ) (α : Torus) {ψ : Torus → ℝ} (h : Continuous ψ) (c : ℕ → ℝ) :
    Continuous (pulse L α ψ c) := by
  unfold pulse
  exact continuous_finsetSum _ fun i _ => continuous_const.mul
    (h.comp (continuous_id.sub continuous_const))

theorem pulse_diff (L : ℕ) (α : Torus) (ψ : Torus → ℝ)
    (c : ℕ → ℝ) (hz : c 0 = 0) (hl : c L = 0) (x : Torus) :
    pulse L α ψ c (x+α) - pulse L α ψ c x =
      pulse L α ψ (fun i => c (i+1)-c i) x := by
  have h : pulse L α ψ c (x+α) = pulse L α ψ (fun i => c (i+1)) x := by
    have he := Finset.sum_range_succ' (fun i : ℕ => c i * ψ (x+α-i • α)) L
    rw [Finset.sum_range_succ,hl,hz] at he
    simpa [pulse,succ_nsmul,add_sub_add_right_eq_sub] using he
  rw [h]
  unfold pulse
  rw [← Finset.sum_sub_distrib]
  simp only [sub_mul]

end Katznelson.Square
end
