module
public import Witness.Labels
/-! Rich labels survive vanishing, stage-dependent error. -/
@[expose] public section
noncomputable section
namespace Witness
open Finset
variable {L : Type} [AddCommGroup L] {g : Gauge L} {l m : ℕ → L}

theorem Rich.perturb (h : Rich g l)
    (hm : ∀ i : ℕ, g.ok (m i - l i) (1/(i + 1 : ℝ))) : Rich g m := by
  intro v δ hd s
  obtain ⟨N,hN⟩ := exists_nat_one_div_lt (half_pos hd)
  obtain ⟨i,hi,ho⟩ := h v (δ/2) (half_pos hd) (s ∪ range N)
  have hn : N ≤ i := Nat.le_of_not_gt (fun e => hi (mem_union_right _ (mem_range.mpr e)))
  refine ⟨i,fun h => hi (mem_union_left _ h),?_⟩
  have a := g.add (hm i) ho
  rw [sub_add_sub_cancel] at a
  have hle : 1/(i+1 : ℝ) ≤ 1/(N+1 : ℝ) := by
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
  exact g.mono a (by linarith)

end Witness
