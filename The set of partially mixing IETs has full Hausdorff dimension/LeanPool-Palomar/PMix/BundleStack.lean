module

public import PMix.BundleVertices

/-! # Coding the split and merged sides of the last and first rectangles -/
@[expose] public section
noncomputable section
namespace PMix.Reversal.Figure
open PMix.Rauzy PMix.Sectors PMix.RoofMap Set MeasureTheory Filter
open scoped Matrix Topology Fin.CommRing
variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}

namespace Canopy
variable [NeZero n] (M : Canopy Ω n)

open Board
variable (b : Bool)

theorem split_meas {p : Ω → Fin n × ℝ} (hp : Measurable p) :
    Measurable (fun u ↦ (M.gear u).board.splitRaw b (p u)) := by
  unfold splitRaw
  exact Measurable.ite (measurableSet_eq_fun hp.fst measurable_const)
      (Measurable.ite (measurableSet_lt hp.snd (M.heights (endLabel n b)))
        (measurable_const.prodMk hp.snd)
        (measurable_const.prodMk (hp.snd.sub (M.heights (endLabel n b)))))
      (((measurable_of_countable Fin.castSucc).comp hp.fst).prodMk hp.snd)

theorem merge_meas {p : Ω → Fin (n+1) × ℝ} (hp : Measurable p) :
    Measurable (fun u ↦ (M.gear u).board.mergeRaw b (p u)) := by
  unfold mergeRaw
  exact Measurable.ite (measurableSet_eq_fun hp.fst measurable_const)
    (measurable_const.prodMk hp.snd)
    (Measurable.ite (measurableSet_eq_fun hp.fst measurable_const)
      (measurable_const.prodMk (hp.snd.add (M.heights (endLabel n b))))
      (((measurable_of_countable (fun i : Fin (n+1) ↦ (i.val : Fin n))).comp hp.fst).prodMk
        hp.snd))

theorem merge_eq (u : Ω) (p : Strip (M.r u)) :
    (((M.gear u).board.stack b).symm p).val = (M.gear u).board.mergeRaw b p.val := by
  let B := (M.gear u).board
  obtain ⟨⟨⟨i,y⟩,hy⟩,rfl⟩ := (B.stack b).surjective p
  rw [Equiv.symm_apply_apply]
  change (i,y) = B.mergeRaw b (B.splitRaw b (i,y))
  by_cases hi : i = 0
  · subst i
    simp only [splitRaw,ite_true]
    split
    · simp [mergeRaw]
    simp [mergeRaw,(ends_ne b).symm]
  simp [splitRaw,hi,mergeRaw,middle hi b,middle hi (!b)]

end Canopy
end PMix.Reversal.Figure
