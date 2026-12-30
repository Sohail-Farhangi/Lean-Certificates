module

public import Sharp.Statements
public import Sharp.Bridges

/-! # Certificate targets for the introduction, Corollary 4.2 and Section 5 -/

@[expose] public section

noncomputable section
open Finset MeasureTheory Filter Topology Real

namespace Sharp

open scoped Filter ComplexConjugate ENNReal

namespace Certified

/-- Theorem 1.2, including the optimal symmetric measure and the exact threshold. -/
theorem theorem_1_2 (s : ℝ) (hs : 2 < s) : ∃ R : Set ℕ, Paper.sharp R s := by
  obtain ⟨R,hR,h⟩ := sharp_nice hs
  exact ⟨R,paper_sharp hR h⟩

/-- Theorem 1.3: the upper bound requires no symmetry assumption. -/
theorem theorem_1_3 (s : ℝ) (hs : 2 < s) (R : Set ℕ) (hR : Paper.nicely R s)
    (σ : Measure Paper.Circle) [IsProbabilityMeasure σ]
    (hz : ∀ r ∈ R, Paper.fourierCoeff σ r = 0) : σ.real {0} ≤ (s-2)/(2*(s-1)) := by
  exact optimal_atom hs (nice_iff_image.mpr hR) σ hz

/-- Section 5: one strictly decreasing family for all real parameters simultaneously. -/
theorem nested_section_5 :
    ∃ R : ℝ → Set ℕ, (∀ s, 2 < s → Paper.sharp (R s) s) ∧
      ∀ s t, 2 < t → t < s → R s ⊂ R t := by
  obtain ⟨R,hR,h⟩ := nested_main
  exact ⟨R,fun s hs => paper_sharp (hR s hs).1 (hR s hs).2,h⟩

/-- Corollary 4.2, for every set with an extremal spectral witness. -/
theorem corollary_4_2 (s : ℝ) (hs : 2 < s) (R : Set ℕ)
    (σ : Measure Paper.Circle) [IsProbabilityMeasure σ]
    (hz : ∀ r ∈ R, Paper.fourierCoeff σ r = 0) (ha : (s-2)/(2*(s-1)) ≤ σ.real {0}) :
    ∀ t : ℝ, t < s → ¬ Paper.nicely R t := by
  exact fun t ht hn => (sharp_exponent hs σ hz ha).1 t ht (nice_iff_image.mpr hn)

/-- Answer to Forrest's question. -/
theorem question_forrest (η : ℝ) (hη : 0 < η) :
    ∃ R : Set ℕ, 0 ∉ R ∧ Paper.nicely R (2+η) ∧ ¬ Paper.nicely R 2 ∧ ¬ Paper.vdc R := by
  obtain ⟨R,hR,hs,ht,hv⟩ := forrest hη
  exact ⟨R,hR,hs,ht,fun e => hv (paper_vdc e)⟩

/-- Answer to Mountakis's question; the law can be symmetric. -/
theorem question_mountakis (b : ℝ) (hb : b < 1/2) :
    ∃ R : Set ℕ, 0 ∉ R ∧ Paper.strongly R ∧ ∃ σ : ProbabilityMeasure Paper.Circle,
      σ.toMeasure.map (fun x => -x) = σ.toMeasure ∧
      (∀ r ∈ R, Paper.fourierCoeff σ r = 0) ∧ b < σ.toMeasure.real {0} := by
  exact mountakis hb

end Certified

end Sharp
