module

public import PCoeff.DefectLastEdge

/-! # A second hit lies near a top coordinate -/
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

variable (h : Room m x z d g) (Z : Floor W p x z d P)

omit [MeasurableEq X] [IsFiniteMeasure μ]
namespace Room
include h Z


theorem locate_high (he : e ∈ Ioc 0 d) (ha : a ∈ base x) (ha' : x m.a ≤ a)
    (hy : y ∈ Ico (3*g) (7*g)) (hc : P a y ∈ clash W (-e) (-e)) :
    ∃ i : Fin k, a ∈ Ico (L p x i) (L p x i+e) := by
  obtain ⟨i,hi⟩ := Z.valid.top_cover ha
  have h₀ : i ≠ m.a := by
    intro heq
    subst i
    have ht := hi.2
    simp [m.axis.2.2.1,position] at ht
    exact ht.not_ge ha'
  let u := a-L p x i
  have hu : u ∈ Ico 0 (x i) := by
    rw [piece,mem_Ico] at hi
    unfold u L
    exact ⟨sub_nonneg.mpr hi.1,by linarith only [hi.2]⟩
  refine ⟨i,hi.1,?_⟩
  by_contra! hn
  have h₁ : e ≤ u := by unfold u; linarith only [hn]
  rw [show a = L p x i+u by unfold u; ring] at hc
  rcases lt_or_ge y (roof p z i) with ht|ht
  · exact Z.interior he.1 hu h₁ ⟨by linarith only [h.good,h.small,he.2,hy.1],ht⟩ hc
  by_cases hb : i = m.b
  · subst i
    exact h.last_edge Z he hu h₁ ⟨ht,hy.2⟩ hc
  unfold roof at ht
  linarith only [h.good,(h.high i h₀).1,h.deep i hb,hy.2,ht]

end Room

end Defect

end PMix.Fixed
