module

public import PMix.ChartDispute

/-! # A uniform displacement comparison for two tests under any coupling -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Matrix
namespace PMix.Reversal
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Sectors PMix.Variation PMix.Zip

variable {n : ℕ} {h x : Row (n+2)} {σ δ : ℝ}

variable {w r : Row (n+2)} {p q : Plane} {l : List (Fin (n+2))}

theorem compare_clash {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {ν : Measure X} {m : Measure Y} [IsFiniteMeasure ν] [IsFiniteMeasure m]
    {a b : X → Y} (ha : MeasurePreserving a ν m) (hb : MeasurePreserving b ν m)
    {E F : Set Y} (he : MeasurableSet E) (hf : MeasurableSet F) :
    ν.real {x | ¬ (a x ∈ E ↔ b x ∈ E)} ≤
      ν.real {x | ¬ (a x ∈ F ↔ b x ∈ F)} + 2*(m.real (E \ F) + m.real (F \ E)) := by
  let D := (E \ F) ∪ (F \ E)
  have hd : MeasurableSet D := (he.diff hf).union (hf.diff he)
  have hs : {x | ¬ (a x ∈ E ↔ b x ∈ E)} ⊆
      {x | ¬ (a x ∈ F ↔ b x ∈ F)} ∪ (a ⁻¹' D ∪ b ⁻¹' D) := by
    intro x
    simp only [D,mem_union,mem_preimage,Set.mem_sdiff,mem_ofPred_eq]
    tauto
  refine (measureReal_mono hs).trans ((measureReal_union_le _ _).trans
    (add_le_add le_rfl ((measureReal_union_le _ _).trans ?_)))
  rw [ha.measureReal_preimage hd.nullMeasurableSet,hb.measureReal_preimage hd.nullMeasurableSet,
    ← two_mul]
  exact mul_le_mul_of_nonneg_left (measureReal_union_le _ _) (by norm_num)

end PMix.Reversal
