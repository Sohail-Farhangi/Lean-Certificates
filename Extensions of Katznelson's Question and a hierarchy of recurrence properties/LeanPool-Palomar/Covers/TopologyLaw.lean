module
public import Covers.Recover
public import Katznelson.Statements

/-! Exact topology on the ergodic measures of the binary witness. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven.Tempo
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Gears Routing Loom Stages Spin Charts

variable {S : Set Profile} {D : Device S} (B : Tempo D)
open scoped ENNReal


set_option synthInstance.maxSize 1024

variable {B} {γ : ℕ → ℝ≥0∞} {C : B.Film}

theorem Classifies.forced (H : B.Classifies γ) (ha : Antichain S) {μ : ProbabilityMeasure C.M}
    (he : C.move.ErgodicLaw μ) {p : S} (hc : Good B.labels.log C.move B.labels.L p.val μ) :
    Assigned C γ p μ := by
  obtain ⟨q,hq⟩ := H.assigns _ (B.down_erg he)
  have hh : Assigned C γ q μ := ⟨he.1,hq⟩
  exact (H.recover ha hh hc).symm ▸ hh

theorem Classifies.transfer (H : B.Classifies γ) (ha : Antichain S) (hs : IsClosed S)
    (C : B.Film) (f : S → ProbabilityMeasure C.M) (hf : ∀ p, C.move.ErgodicLaw (f p))
    (hg : ∀ p, Good B.labels.log C.move B.labels.L p.val (f p)) :
    Nonempty (S ≃ₜ C.model.act.Boundary) := by
  let π : Factor C.move C.model.act := C.second
  have law (p : S) := H.forced ha (hf p) (p:=p) (hg p)
  let g : S → C.model.act.Boundary := fun p => ⟨(f p).map π.f,π.ergodic (hf p)⟩
  have cg : Continuous g := ((ProbabilityMeasure.continuous_map π.cont).comp
    (H.cont law)).subtype_mk _
  have inj : Injective g := by
    intro p q he
    have e : (f p).map π.f = (f q).map π.f := congrArg Subtype.val he
    have hbad : ¬ C.model.act.Recurrent B.R :=
      fun h => (B.avoids C).2 (h _ C.model.clopen.isOpen (B.avoids C).1)
    apply Subtype.ext
    apply (B.labels.directed B.positive).unique (L:=B.labels.L) (μ:=(f q).map π.f)
      C.model.minimal hbad
    · rw [← e]
      exact fun u => Reading.carries_map π (hg p u)
    exact fun u => Reading.carries_map π (hg q u)
  have sur : Surjective g := by
    intro ν
    obtain ⟨μ,he,hq⟩ := π.lift_ergodic (ν:=ν.val) ν.property
    obtain ⟨p,hp⟩ := H.assigns _ (B.down_erg he)
    have hx : f p = μ := H.single (law p) ⟨he.1,hp⟩
    exact ⟨p,Subtype.ext (by change (f p).map π.f = ν.val; rwa [hx])⟩
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp hs.isCompact
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f:=Equiv.ofBijective g ⟨inj,sur⟩) cg⟩

end Katznelson.Eleven.Tempo
end
