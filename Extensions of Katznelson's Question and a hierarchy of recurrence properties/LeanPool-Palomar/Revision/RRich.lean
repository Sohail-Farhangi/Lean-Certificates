module
public import Revision.RGap
public import Revision.RReduced
public import Revision.BackSet

/-! Each irreducible cocycle is rich: a failed transition supplies a nonconstant profile. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace Reduction
open TopologicalSpace
variable {Z : Process} {K : Type} [Group K] [MetricSpace K] [CompactSpace K]
  [IsTopologicalGroup K] [MeasurableSpace K] [BorelSpace K]


namespace Raw
variable (p : Raw Z K) (D : Set Z.Y) (u : K)
open scoped Classical

def irreducible := ∀ H : Subgroup K, IsClosed (H : Set K) → p.fits H → ⊤ ≤ H

def rich (h : Z.Ergodic) (hm : p.irreducible) : RegisterAction.Cocycle Z K where
  C := p.c
  meas i U ho := p.meas i ho.measurableSet
  add := p.add
  rich := by
    intro B A hb ha U ho hn
    obtain ⟨v,hv⟩ := hn
    obtain ⟨ε,he,hs⟩ := Metric.isOpen_iff.mp ho v hv
    let F := p.signal A v ha.1
    by_contra no
    let V (i : ℤ) := B ∩ Z.R i ⁻¹' A ∩ p.c i ⁻¹' U
    have hz (i : ℤ) : ∀ᵐ z ∂Z.μ, z ∉ V i := by
      have hh : Z.μ (V i) = 0 := by
        by_contra hh
        have hx : Z.Pos (V i) := ⟨(hb.1.inter ((Z.mp i).measurable ha.1)).inter
          (p.meas i ho.measurableSet),pos_iff_ne_zero.mpr hh⟩
        exact no ⟨i,V i,hx,fun _ a => ⟨a.1.1,a.1.2,a.2⟩⟩
      exact ae_iff.mpr (by simpa only [not_not] using! hh)
    obtain ⟨w,hw,hw',⟨i,hi⟩,hmiss⟩ := ZeroCase.extract_ae hb.2.ne'
      ((F.reduced h).and ((visits h ha).and (ae_all_iff.mpr hz)))
    have hp : 0 < F.F w 1 :=
      p.misses A v he (fun j hj hv' => hmiss j ⟨⟨hw,hj⟩,hs hv'⟩)
    have hl : F.F w ((p.c i w)⁻¹*v) ≤ 0 := p.hits A v hi
    exact F.proper w (ne_of_lt (hl.trans_lt hp)) (hm _ (F.stab_closed w) hw')

end Raw
end Reduction

end Katznelson.Lifting
end
