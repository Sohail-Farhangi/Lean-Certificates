module
public import Revision.YTBase

/-! A compact principal bundle, respecting the named lower map almost everywhere. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

namespace Generic.Right
variable {X K : Type} [TopologicalSpace X] [Group K] [MetricSpace K]
    {T : System X} [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [MetrizableSpace X]
    (s : Right T K) {μ : ProbabilityMeasure X}
variable [CompactSpace K] [IsTopologicalGroup K]

theorem based_step (h : T.ErgodicLaw μ) (Z : Process)
    [TopologicalSpace Z.Y] [BorelSpace Z.Y] [T2Space Z.Y]
    (π : X → Z.Y) (hp : Continuous π)
    (hm : MeasurePreserving π (μ:Measure X) Z.μ)
    (hi : ∀ j x, π (T j x) = Z.R j (π x))
    (hs : ∀ x y, π x = π y → ∃ k, s.act k x = y)
    (free : ∀ x, Injective fun k => s.act k x)
    (stay : ∀ k x, π (s.act k x) = π x) :
    BasedStep (Z:=Z) (Y:=measured h.1) π := by
  let H := s.stabilizer μ
  let : CompactSpace H := isCompact_iff_compactSpace.mp (s.closed μ).isCompact
  let : MeasurableSpace H := borel H
  let : BorelSpace H := ⟨rfl⟩
  obtain ⟨b,hb,he,hx⟩ := s.transitive h hp hm hs
  have hr (j : ℤ) : ∀ᵐ y ∂Z.μ, ∃ k, s.act k (b (Z.R j y)) = T j (b y) := by
    filter_upwards [he,(Z.mp j).quasiMeasurePreserving.ae he] with y hy hy'
    exact hs _ _ (by rw [hi,hy.2,hy'.2])
  obtain ⟨a,ha⟩ := s.cocycle (Z:=Z) hb (he.mono fun _ h' => h'.1) h.1 hr free
  let η := CompactGrid.law (G:=H)
  have : η.IsOpenPosMeasure := by unfold η CompactGrid.law; infer_instance
  refine ⟨H,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    η,inferInstance,inferInstance,this,a,⟨_,s.averaged hm hb hx η,?_⟩,?_⟩
  swap
  ·
    filter_upwards [(measurePreserving_fst (μ:=Z.μ) (ν:=η)).quasiMeasurePreserving.ae he] with p hh
    exact (stay _ _).trans hh.2
  intro j
  have he' := (measurePreserving_fst (μ:=Z.μ) (ν:=η)).quasiMeasurePreserving.ae (ha j)
  filter_upwards [he'] with p hh
  change s.act ((a.c j p.1 * p.2 : H) : K) (b (Z.R j p.1)) =
    T j (s.act p.2 (b p.1))
  rw [Subgroup.coe_mul,s.mul,hh,s.commute]

end Generic.Right


end Katznelson.Lifting
end
