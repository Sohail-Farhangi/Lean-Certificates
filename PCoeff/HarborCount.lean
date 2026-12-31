module

public import PCoeff.HarborSingle

/-! # Counting disjoint pullbacks of isolated visits -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed



namespace RankBand
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
open scoped Matrix
variable {k n m l : ℕ} {p : Rows (Fin k)} {x z f : Fin k → ℝ} {i j : Fin k}
  {a b c d r s t u v y : ℝ} {T : ℝ → ℝ} {U V : List (Fin k)}


namespace Harbor
open Traverse Traverse.Region
variable {q r : Rows (Fin k)} {e : Arrow (Fin k)} {M : List (Arrow (Fin k))}
  {y v : Fin k → ℝ} {N : ℕ}


variable {A G B : Set ℝ}

def Alone (T : ℝ → ℝ) (A G B : Set ℝ) (n : ℕ) :=
  ∀ a ∈ A, ∀ j < n, T^[j] a ∈ B → ∀ i < n, T^[i] a ∈ G → i = j

theorem alone_le (ht : MeasurePreserving T (volume.restrict A) (volume.restrict A))
    (hf : volume A ≠ ∞) (hm : MeasurableSet A) (hb : MeasurableSet B)
    (ha : B ⊆ A) (hg : B ⊆ G) (h : Alone T A G B n) :
    n * volume.real B ≤ volume.real (A ∩ single T G n) := by
  let E (j : ℕ) := (T^[j] ⁻¹' B) ∩ A
  have hm' (j) : MeasurableSet (E j) := (hb.preimage (ht.iterate j).measurable).inter hm
  have he (j) : volume.real (E j) = volume.real B := by
    have hy := (ht.iterate j).measureReal_preimage hb.nullMeasurableSet
    simpa only [Measure.real,Measure.restrict_apply hb,
      Measure.restrict_apply (hb.preimage (ht.iterate j).measurable),inter_eq_left.mpr ha,E]
      using hy

  have hs : (⋃ j ∈ Finset.range n, E j) ⊆ A ∩ single T G n := by
    intro a ha'
    obtain ⟨j,hj,hc,hd⟩ := Set.mem_iUnion₂.mp ha'
    have hl := Finset.mem_range.mp hj
    exact ⟨hd,j,hl,hg hc,h a hd j hl hc⟩
  have hl := measureReal_mono hs (measure_ne_top_of_subset inter_subset_left hf)
  rw [measureReal_biUnion_finset _ (fun j _ ↦ hm' j)
    (fun j _ ↦ measure_ne_top_of_subset inter_subset_right hf)] at hl
  · simpa only [he,Finset.sum_const,Finset.card_range,nsmul_eq_mul] using hl
  intro i hi j hj hij
  exact Set.disjoint_left.mpr fun a h₀ h₁ ↦ hij (h a h₀.2 j (Finset.mem_range.mp hj)
    h₁.1 i (Finset.mem_range.mp hi) (hg h₀.1))

end Harbor
end RankBand
end PMix.Fixed
