module
public import Revision.XCPPatterns

/-! Furstenberg correspondence for arbitrary finite families of integer positions, and its bounded-size entropy corollary. -/
@[expose] public section
noncomputable section
namespace Katznelson.Correspondence
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MeasureTheory Paper
open scoped ENNReal BoundedContinuousFunction

open Lifting TailBound

theorem regular_of_patterns {F : Set (Finset ℤ)} (h : Patterns F) :
    DensityRegular F (fun _ => True) := by
  intro Z _ A ha
  by_contra he
  have avoid : ∀ᵐ x ∂Z.μ, ∀ I ∈ F, ∀ b : ℤ, ¬∀ i ∈ I, i+b ∈ orbit Z A x := by
    simp only [ae_all_iff]
    intro I hi b
    have ho : MeasurableSet (block Z A I) :=
      block_meas (fun i _ => (Z.mp i).measurable ha.1)
    have hz : Z.μ (block Z A I) = 0 :=
      nonpos_iff_eq_zero.mp (le_of_not_gt fun hp => he ⟨I,hi,hp⟩)
    have ht : ∀ᵐ x ∂Z.μ, x ∉ Z.R b ⁻¹' block Z A I := by
      rw [ae_iff]; simp only [not_not]
      exact ((Z.mp b).measure_preimage ho.nullMeasurableSet).trans hz
    filter_upwards [ht] with x hx h'
    apply hx
    intro i hi'
    rw [← Z.add]
    exact h' i hi'
  have hp : 0 < Z.μ.real A := ENNReal.toReal_pos ha.2.ne' (measure_ne_top _ _)
  obtain ⟨x,hx,hm⟩ := visits (frac Z A) (fun n => (analyze Z ha.1 n).1)
    (between Z A) hp (fun n => (analyze Z ha.1 n).2) avoid
  have hd : Positive (orbit Z A x) := by
    refine ⟨_,half_pos hp,fun N => ?_⟩
    obtain ⟨m,he',ht⟩ := hm N
    rw [frac_count,le_div_iff₀ (by positivity)] at ht
    exact ⟨m,he',0,ht⟩
  obtain ⟨I,hi,b,hb⟩ := h _ ((positive_iff _).mpr hd)
  exact hx I hi b hb

theorem patterns_iff (F : Set (Finset ℤ)) :
    Patterns F ↔ DensityRegular F (fun _ => True) :=
  ⟨regular_of_patterns,patterns_of_regular⟩

theorem bounded_patterns {F : Set (Finset ℤ)} {n : ℕ} (hF : ∀ I ∈ F, I.card ≤ n) :
    Patterns F ↔ DensityRegular F ZeroEntropy := (patterns_iff F).trans (TailBound.zero_iff hF).symm

end Katznelson.Correspondence
end
