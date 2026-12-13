module
public import Szemeredi.GraphParts

@[expose] public section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward

/-! # Conditional independence of every new face -/

open Seeds Parts

variable {d : ℕ} {Ω : Type} {a b c x y : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem RelativeTo.narrow
    (h : RelativeTo μ a b c) (ha : a ≤ m) (hb : b ≤ m) (hx : x ≤ b) (hy : y ≤ x)
    (hc : c ≤ y) : RelativeTo μ a x y := by
  intro A hA
  exact (h.shrink ha hb hx (hc.trans hy) A hA).trans (h.shrink ha hb (hy.trans hx) hc A hA).symm

namespace Split

variable {F H : SetOf d → MeasurableSpace Ω} (S : Split μ F H)

abbrev combined (F H : SetOf d → MeasurableSpace Ω) (j : Face (d+1)) :=
  if star j then F (tail j) else H (tail j)

include S
omit [IsProbabilityMeasure μ] in
theorem combined_le (i : Face (d+1)) : combined F H i ≤ F (tail i) := by
  unfold combined
  split
  · exact le_rfl
  · exact S.sub _

omit [IsProbabilityMeasure μ] in
theorem combined_mono : Monotone (combined F H) := by
  intro i j hij
  obtain ⟨h1,h2⟩ := (Parts.le_iff i j).mp hij
  unfold combined
  by_cases hj : star j
  · simp only [hj,↓reduceIte]
    exact (S.combined_le i).trans (S.mono h1)
  · simp only [hj,mt h2 hj,↓reduceIte]
    exact S.monoH h1

omit [IsProbabilityMeasure μ] in
theorem plain_old (j : Face (d+1)) (hj : ¬star j) :
    previous (combined F H) j ≤ previous F (tail j) := by
  refine iSup_le fun i => iSup_le fun hi => (S.combined_le _).trans (le_localField F ?_)
  exact fun h => hi ((Parts.le_iff _ _).mpr ⟨h,fun x => (hj x).elim⟩)

omit [IsProbabilityMeasure μ] in
theorem full_old (j : Face (d+1)) :
    previous (combined F H) j ≤ previous F (tail j) ⊔ ⨆ i, H i := by
  refine iSup_le fun i => iSup_le fun hi => ?_
  by_cases h : star i
  · refine (S.combined_le i).trans ((le_localField F ?_).trans le_sup_left)
    exact fun e => hi ((Parts.le_iff _ _).mpr ⟨e,fun _ => h⟩)
  · simp only [combined,h,↓reduceIte]
    exact (le_iSup H (tail i)).trans le_sup_right

omit S [IsProbabilityMeasure μ] m in
theorem plain_parent (j : Face (d+1)) :
    lower H (tail j) ≤ lower (combined F H) j := by
  apply iSup_le
  intro s
  apply iSup_le
  intro hs
  have h := le_localField (combined F H) (show bare s ∈ Iio j from bare_lt hs)
  simpa only [combined,bare_plain,bare_tail,↓reduceIte] using h

omit S [IsProbabilityMeasure μ] m in
theorem full_parent (j : Face (d+1)) (hj : star j) :
    lower F (tail j) ⊔ H (tail j) ≤ lower (combined F H) j := by
  refine sup_le (iSup_le fun s => iSup_le fun hs => ?_) ?_
  · have h := le_localField (combined F H)
      (show full ⟨s,ne_top_of_lt hs⟩ ∈ Iio j from full_lt hs hj)
    simpa only [combined,full_star,full_tail,↓reduceIte] using h
  · have h := le_localField (combined F H)
      (show bare (tail j) ∈ Iio j from bare_lt_star hj)
    simpa only [combined,bare_plain,bare_tail,↓reduceIte] using h

theorem hierarchy (j : Face (d+1)) :
    RelativeTo μ (combined F H j) (previous (combined F H) j) (lower (combined F H) j) := by
  have hlo := past (combined F H) j
  by_cases hj : star j
  · have ht := RelativeTo.narrow (S.residual (tail j)) (S.le (tail j))
      (sup_le (S.le_away _) (iSup_le fun i => (S.sub i).trans (S.le i)))
      (S.full_old j) hlo (full_parent j hj)
    simpa only [combined,hj,↓reduceIte] using ht
  · have ht := RelativeTo.narrow (S.first (tail j)) ((S.sub (tail j)).trans (S.le (tail j)))
      (S.le_away _) (S.plain_old j hj) hlo (plain_parent j)
    simpa only [combined,hj,↓reduceIte] using ht

end Split
end Szemeredi.Graph
