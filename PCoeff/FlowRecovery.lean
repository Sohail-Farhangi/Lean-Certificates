module

public import PCoeff.FlowWord

/-! # Recovering rectangular agreement sets on the suspension -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed



namespace Defect
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
variable {X : Type*} [MeasurableSpace X] [MeasurableEq X] {μ : Measure X} [IsFiniteMeasure μ]
  {W : Axes μ} {k : ℕ} {p : Rows (Fin k)} {x z : Fin k → ℝ} {i j : Fin k}
  {d K M s t a b u v y : ℝ} {P : ℝ → ℝ → X}

open PMix.Fixed.Order
variable {m : Marks p} {g e : ℝ}

open scoped Matrix
variable {f : Fin k → ℝ} {hm : Measurable (Function.uncurry P)}
  {Z : Floor W p x z d P} {q : X} {r : ℝ} {w : List (Fin k)}


omit [MeasurableEq X] [IsFiniteMeasure μ]

theorem zone_parts {G : Set ℝ} {w : ℝ}
    (he : (u,y) ∈ zone G r w a b) :
    u ∈ Ico 0 w ∧ y ∈ Ico a b ∧ r+u ∈ G := by
  have hh : u+r ∈ G ∩ Ico r (r+w) := he.1
  exact ⟨⟨by linarith only [hh.2.1],by linarith only [hh.2.2]⟩,he.2,by rw [add_comm]; exact hh.1⟩

theorem recover (Z : Floor W p x z d P) (hm : Measurable (Function.uncurry P))
    (hs : |s| ≤ d) (hw : ∀ i, d ≤ x i) (f : Fin k → ℝ) (i : Fin k) :
    zone (Edge.good p x f s) (L p x i) (x i) 0 (L p z i) ∪
      zone (Edge.good p x f s) (R p x i) (x i) (L p z i) (roof p z i) ⊆
      (cell Z hm i).pull (seek W s (height p z ⬝ᵥ f)) := by
  rintro ⟨u,y⟩ hq
  have hr : L p z i ≤ roof p z i := by rw [roof]; linarith only [Z.below i]
  rcases hq with h|h
  · obtain ⟨hu,hy,hg⟩ := zone_parts h
    refine ⟨⟨hu,?_⟩,Z.of_good hs (fun a ha ↦ Z.shift_low ha (hw i) hu hy) hg⟩
    change y ∈ Ico 0 (height p z i)
    rw [height_roof]
    exact ⟨hy.1,hy.2.trans_le hr⟩
  obtain ⟨hu,hy,hg⟩ := zone_parts h
  refine ⟨⟨hu,?_⟩,Z.of_good hs (fun a ha ↦ Z.shift_high ha (hw i) hu hy) hg⟩
  change y ∈ Ico 0 (height p z i)
  rw [height_roof]
  exact ⟨(Z.above i).trans hy.1,hy.2⟩

end Defect
end PMix.Fixed
