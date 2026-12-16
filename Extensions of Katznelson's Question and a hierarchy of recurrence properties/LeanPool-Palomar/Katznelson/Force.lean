module
public import Katznelson.Rectangles
public import Katznelson.Cross

/-! The injection of profiles into the genuine ergodic probabilities,
not into tuples of formal labels. -/
@[expose] public section
noncomputable section
namespace Katznelson
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ENNReal

def Archive.Repeats (D : Archive) := ∀ k n, ∃ i ≥ n, D.question i = k

variable {D : Archive} {L : ℕ → ℕ} {X : Type} [TopologicalSpace X]
  [CompactSpace X] [MetrizableSpace X] [MeasurableSpace X] [BorelSpace X]
  {T : System X}

theorem graph_cluster (h : D.Repeats) (T : System X) (μ : ProbabilityMeasure X)
    (L : ℕ → ℕ) (k : ℕ) :
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧ (∀ᶠ n in atTop, D.question (φ n) = k) ∧
      ∃ ν, Tendsto (fun n => graphLaw T μ (L (φ n))) atTop (𝓝 ν) := by
  choose ψ hψ hi using h k
  have hψ' : Tendsto ψ atTop atTop := tendsto_atTop_mono hψ tendsto_id
  obtain ⟨ν,_,φ,hφ,hv⟩ := isCompact_univ.tendsto_subseq
    (x := fun n => graphLaw T μ (L (ψ n))) (fun _ => mem_univ _)
  exact ⟨ψ ∘ φ,hψ'.comp hφ.tendsto_atTop,Eventually.of_forall fun n => hi _,ν,hv⟩

theorem profile_unique (hm : T.Minimal) (hbad : ¬ T.Recurrent D.forbidden)
    (h0 : 0 ∉ D.forbidden) (hr : D.Repeats) {p q : Profile} {μ : ProbabilityMeasure X}
    (hp : Carries D T L p μ) (hq : Carries D T L q μ) : p = q := by
  funext k
  obtain ⟨φ,hφ,hk,ν,hv⟩ := graph_cluster hr T μ L k
  obtain ⟨z,hz,hz'⟩ := ((hp k φ hφ hk ν hv).and (hq k φ hφ hk ν hv)).exists
  have hd := disjoint_left.mp (Archive.cross h0 hm hbad k)
  cases hh : p k <;> cases hh' : q k <;> rw [hh] at hz <;> rw [hh'] at hz'
  · exact False.elim (hd hz hz')
  · exact False.elim (hd hz' hz)

theorem force_cardinal [Nonempty X] {P : Set Profile} (hm : T.Minimal)
    (hbad : ¬ T.Recurrent D.forbidden) (h0 : 0 ∉ D.forbidden) (hr : D.Repeats)
    {η : ℕ → ℝ≥0∞} (hη : ∑' i, η i ≠ ∞) (h : ∀ p ∈ P, Available D L η p) :
    Nonempty (P ↪ T.Boundary) := by
  choose f hf hc using fun p : P => force D T p.val L hη (h p.val p.property)
  refine ⟨⟨fun p => ⟨f p,hf p⟩,?_⟩⟩
  intro p q he
  have he' : f p = f q := congrArg Subtype.val he
  have hs := hc p
  rw [he'] at hs
  exact Subtype.ext (profile_unique hm hbad h0 hr hs (hc q))

end Katznelson
end
