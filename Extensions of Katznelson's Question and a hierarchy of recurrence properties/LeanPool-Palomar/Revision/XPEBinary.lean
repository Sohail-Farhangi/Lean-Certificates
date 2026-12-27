module
public import Revision.XPEPull

/-! A standard Borel, invertible symbolic model with zero measure entropy for Proposition 29.2. -/
@[expose] public section
noncomputable section
namespace Katznelson.TailBound.Symbols
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Lifting MeasureTheory
open scoped ENNReal

variable {Z : Process} {A : Set Z.Y}

theorem one_positive (h : Z.Pos A) : 0 < (law h.1 : Measure Bits) atOne := by
  rw [← (read_mp h.1).measure_preimage one_clopen.isClosed.measurableSet.nullMeasurableSet]
  have e : read Z A ⁻¹' atOne = A := by
    ext x
    simp [read,atOne,Z.zero]
  rw [e]
  exact h.2

theorem binary29_2 (h : Z.Pos A) (n : ℕ) :
    ∃ (ν : ProbabilityMeasure Bits) (hi : σ.InvariantLaw ν),
      ZeroEntropy (measured hi) ∧ IsClopen atOne ∧ 0 < (ν : Measure Bits) atOne ∧
      ∀ I : Finset ℤ, 1 ≤ I.card → I.card ≤ n →
        (ν : Measure Bits) {x | ∀ i ∈ I, x i = 1} ≤ Z.μ (block Z A I) := by
  obtain ⟨W,B,hz,hb,he⟩ := proposition29_2 h n
  refine ⟨law hb.1,inv hb.1,pull (Y:=measured (inv hb.1)) (read W B) (read_mp hb.1)
    (fun j x => read_eq j x) hz,one_clopen,one_positive hb,?_⟩
  exact fun I hp hl => (probabilities hb.1 I).trans_le (he I hp hl)


end Katznelson.TailBound.Symbols
end
