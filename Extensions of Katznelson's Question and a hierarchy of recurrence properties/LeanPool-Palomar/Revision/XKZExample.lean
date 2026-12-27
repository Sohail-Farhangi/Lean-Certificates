module
public import Revision.XKZHalf

/-! The complete example recalled in §§1.1 and 3.2, including the passage
to an ergodic measure on the actual orbit closure. -/
@[expose] public section
noncomputable section
namespace Katznelson.Correspondence.Kriz
open Finset
open Filter Topology Function
open TopologicalSpace

open MeasureTheory Paper

theorem section1_1 {ε : ℝ} (he : 0 < ε) :
    ∃ (R : Set ℕ) (A : Set ℤ) (d : ℝ) (μ : ProbabilityMeasure (Y A)),
      0 ∉ R ∧ ChromaticRec R ∧ TopRec R ∧ ¬ MR R ∧
      Independent A R ∧ ¬ Syndetic A ∧ Tendsto (symmetric A) atTop (𝓝 d) ∧
      0 < d ∧ 1/2 - ε < d ∧ d ≤ upperBanach A ∧ upperBanach A ≤ 1/2 ∧
      (∀ B : Box, ¬ B.region ⊆ Diff A) ∧
      Ergodic ((shift A) 1) (μ : Measure _) ∧
      d ≤ (μ : Measure _).real (one A) ∧ (μ : Measure _).real (one A) ≤ 1/2 ∧
      ∀ n ∈ R, one A ∩ shift A n ⁻¹' one A = ∅ := by
  obtain ⟨R,A,d,hz,hc,hi,ht,hp,hd,_⟩ := near_half he
  obtain ⟨μ,hm,hu⟩ := law A
  have h := from_symmetric ht
  obtain ⟨hr,hn,hs,hb,hl⟩ := consequences hc hi (hp.trans_le h)
  refine ⟨R,A,d,μ,hz,hc,hr,hn,hi,hs,ht,hp,hd,h,hl,hb,?_,h.trans hu,?_,?_⟩
  · apply (ergodic_iff ((shift A).homeo 1) μ).mp
    rwa [recover]
  · obtain ⟨n,hn,hp',_⟩ := top_bohr hr 1 Nat.one_pos 1 one_pos 0
    have hle : (μ : Measure (Y A)).real (one A ∪ shift A n ⁻¹' one A) ≤ 1 := by simp
    have ho := (clopen A).isOpen.measurableSet
    rw [measureReal_union (Set.disjoint_iff_inter_eq_empty.mpr (avoids A hi n hn hp'))
      ((hm.1 n).measurable ho), (hm.1 n).measureReal_preimage ho.nullMeasurableSet] at hle
    linarith
  · intro n hn
    exact avoids A hi n hn (Nat.pos_of_ne_zero (fun heq => hz (heq ▸ hn)))

end Katznelson.Correspondence.Kriz
end
