module
public import Revision.RStep

/-! Lemma 16.2(2) with divergence rather than monotonicity. No extra density hypothesis on the powers is needed. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

variable {G : Type} [Group G] [TopologicalSpace G] {T : G} {Y Z : Process}

def JointPowers (T : G) :=
  ∀ {Q : Type} [Group Q] [TopologicalSpace Q] [CompactSpace Q]
    [IsTopologicalGroup Q] [MetrizableSpace Q] (k : Q),
    ∃ n : ℕ → ℕ, Tendsto n atTop atTop ∧ Tendsto (fun i => T^n i) atTop (𝓝 T) ∧
      Tendsto (fun i => k^n i) atTop (𝓝 1)

theorem JointPowers.cyclic (h : JointPowers T) : Cyclic T := by
  intro Q _ _ _ _ _ _ k
  obtain ⟨n,hn,ht,hk⟩ := h k
  obtain ⟨f,hf,hs⟩ := strictMono_subseq_of_tendsto_atTop hn
  exact ⟨n ∘ f,hs,ht.comp hf.tendsto_atTop,hk.comp hf.tendsto_atTop⟩

theorem printed16_2_cyclic [IsTopologicalGroup G] (s : SkewStep Z Y) (hz : Z.Ergodic)
    (hg : ∀ a : ℤ, Good T Z (T^a)) (h : JointPowers T) (a : ℤ) : Good T Y (T^a) :=
  skew16_2_cyclic s hz hg h.cyclic a


end Katznelson.Lifting
end
