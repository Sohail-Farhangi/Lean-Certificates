module
public import Covers.Contrast
public import Covers.Track

/-! Continuity by the closed graph of the full-profile estimate. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven.Tempo
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Gears Routing Loom Stages Spin Charts

variable {S : Set Profile} {D : Device S} (B : Tempo D)
open scoped ENNReal


def Accurate (D : Device S) (γ : ℕ → ℝ≥0∞) (p : S) (μ : ProbabilityMeasure D.X) :=
  ∀ t, (μ:Measure D.X) {x | profile t x ≠ Belief.Law.point p} ≤ γ t

structure Classifies (γ : ℕ → ℝ≥0∞) : Prop where
  decay : Tendsto γ atTop (𝓝 0)
  assigns : ∀ μ, B.flow.ErgodicLaw μ → ∃ p : S, Accurate D γ p μ
  unique : ∀ {μ ν} (p : S), B.flow.InvariantLaw μ → B.flow.InvariantLaw ν →
    Accurate D γ p μ → Accurate D γ p ν → μ = ν

variable {B} {γ : ℕ → ℝ≥0∞} {C : B.Film}

def Assigned (C : B.Film) (γ : ℕ → ℝ≥0∞) (p : S) (μ : ProbabilityMeasure C.M) :=
  C.move.InvariantLaw μ ∧ Accurate D γ p (B.down C μ)

theorem Classifies.single (H : B.Classifies γ) {μ ν : ProbabilityMeasure C.M}
    {p : S} (hm : Assigned C γ p μ) (hn : Assigned C γ p ν) : μ = ν :=
  B.faithful hm.1 hn.1 (H.unique p (B.down_inv hm.1) (B.down_inv hn.1) hm.2 hn.2)

set_option synthInstance.maxSize 1024 in
theorem Classifies.cont (H : B.Classifies γ) {f : S → ProbabilityMeasure C.M}
    (h : ∀ p, Assigned C γ p (f p)) : Continuous f := by
  apply continuous_iff_isClosed_graph.mpr
  let K (t : ℕ) := {z : S × ProbabilityMeasure D.X |
    (z.2:Measure D.X) {x | profile t x ≠ Belief.Law.point z.1} ≤ γ t}
  let u (z : S × ProbabilityMeasure C.M) := (z.1,B.down C z.2)
  have hc (t : ℕ) : IsClosed (K t) :=
    track_fixed (profile_cont _) Belief.Law.point_cont _
  have hu : Continuous u := continuous_fst.prodMk ((B.down_cont C).comp continuous_snd)
  have eq : Function.graph f =
      {x : S × ProbabilityMeasure C.M | C.move.InvariantLaw x.2} ∩
      ⋂ t, u ⁻¹' K t := by
    ext ⟨p,μ⟩
    change (f p = μ) ↔ _
    constructor
    · rintro rfl
      exact ⟨(h p).1,mem_iInter.mpr (h p).2⟩
    rintro ⟨hm,hh⟩
    exact H.single (h p) ⟨hm,fun i => mem_iInter.mp hh i⟩
  rw [eq]
  exact (C.move.law_closed.preimage continuous_snd).inter
    (isClosed_iInter fun t => (hc t).preimage hu)

end Katznelson.Eleven.Tempo
end
