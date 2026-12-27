module
public import Revision.XCPLaw
public import Katznelson.Generator

/-! Symmetric densities, the disjoint-translates bound and the Kříž–McCutcheon transfer of §1.1. -/
@[expose] public section
noncomputable section
namespace Katznelson.Correspondence
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MeasureTheory Paper
open scoped ENNReal BoundedContinuousFunction

def symmetric (A : Set ℤ) (n : ℕ) := proportion A (2*n+1) (-(n:ℤ)-1)

theorem from_symmetric {A : Set ℤ} {d : ℝ} (h : Tendsto (symmetric A) atTop (𝓝 d)) :
    d ≤ upperBanach A := by
  by_contra! he
  obtain ⟨r,h₁,h₂⟩ := exists_between he
  have ht : Tendsto (fun n : ℕ => 2*n+1) atTop atTop :=
    tendsto_atTop_mono (fun i => show i ≤ 2*i+1 by omega) tendsto_id
  obtain ⟨n,hn,h'⟩ := ((h.eventually (lt_mem_nhds h₂)).and
    (ht.eventually (eventually_lt_of_limsup_lt h₁ (bounded A)))).exists
  exact (hn.trans_le (le_maximal A (2*n+1) _)).not_ge h'.le

variable {R : Set ℕ} {A : Set ℤ}
theorem half (h : Independent A R) (n : ℕ) (hn : n ∈ R) (hp : 0 < n) :
    upperBanach A ≤ 1/2 := by
  obtain ⟨μ,he,hm⟩ := law A
  have hu : (μ : Measure (Y A)).real (one A ∪ shift A n ⁻¹' one A) ≤ 1 := by simp
  have ho := (clopen A).isOpen.measurableSet
  rw [measureReal_union (Set.disjoint_iff_inter_eq_empty.mpr (avoids A h n hn hp))
    ((he.1 n).measurable ho), (he.1 n).measureReal_preimage ho.nullMeasurableSet] at hu
  linarith

theorem survives {d ε : ℝ} (h : Independent A R)
    (hv : Tendsto (symmetric A) atTop (𝓝 d)) (hd : 1/2-ε < d) :
    ∃ μ : ProbabilityMeasure (Y A), Ergodic ((shift A) 1) (μ : Measure _) ∧
      1/2-ε < (μ : Measure _).real (one A) ∧
      ∀ n ∈ R, 0 < n → one A ∩ shift A n ⁻¹' one A = ∅ := by
  obtain ⟨μ,he,hm⟩ := law A
  refine ⟨μ,?_,hd.trans_le ((from_symmetric hv).trans hm),avoids A h⟩
  apply (ergodic_iff ((shift A).homeo 1) μ).mp
  rwa [recover]

end Katznelson.Correspondence
end
