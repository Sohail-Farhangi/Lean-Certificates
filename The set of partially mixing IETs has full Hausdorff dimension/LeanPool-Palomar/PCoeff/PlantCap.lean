module

public import PCoeff.PlantStock

/-! # Uniform length and roof bounds for the expanded schedule -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}

open Real Pressure PMix.Tree
open scoped Classical
namespace Plant
variable {α ι : Type} [Fintype ι] {G : Gauge α} {p ε : ℝ} {n : ℕ}

open Site Charts
variable (F : Free G p ι) (S : ℕ → Option (Bundle α))


theorem cap (h : (Set.range S).Finite) :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ i, ((sites F S i).len:ℝ) ≤ B) ∧
      ∀ i a, G.roof _ ((sites F S i).word a) ≤ B := by
  let f (w : Bundle α) : ℝ := max (w.len:ℝ) (G.roof _ w.word)
  obtain ⟨B,hB⟩ := ((stock_finite F S h).image f).bddAbove
  have hb (i : ℕ) (a : (sites F S i).letters) :
      f (collect (sites F S i) a) ≤ max 0 B :=
    (hB (Set.mem_image_of_mem f (in_stock F S i a))).trans (le_max_right _ _)
  refine ⟨_,le_max_left _ _,fun i ↦ ?_,fun i a ↦ (le_max_right _ _).trans (hb i a)⟩
  exact (le_max_left _ _).trans (hb i (assign F (S i) F.P.period))

end Plant


end Radial

end PMix.Fixed
