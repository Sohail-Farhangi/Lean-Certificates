module
public import Revision.ABundle

/-! Translation of the base conjugates the entire array by one compact isometry. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
variable {Z P : Plane} {K : Type} [Group K] [MetricSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K] {ν : Measure K}
  [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
namespace Bundle
variable (p : Bundle Z P ν) (x : P.H)

open Spectral

theorem rule (a c : Pair) : ∀ᵐ z ∂Z.μ,
    p.field x z (a+c) = (regular ν).A (p.c c z)⁻¹ (p.field x (Z.S c z) a) := by
  filter_upwards [p.field_ae x (a+c),
    (Z.mp c).quasiMeasurePreserving.ae (p.field_ae x a),Measure.ae_ae_of_ae_prod (p.eq c)]
    with z ha hb hc
  apply Lp.ext
  let g := (p.c c z)⁻¹
  have h := measurePreserving_mul_left ν g⁻¹
  refine ha.trans (EventuallyEq.trans ?_ (Lp.coeFn_compMeasurePreserving _ h).symm)
  refine EventuallyEq.trans ?_ (hb.comp_tendsto h.quasiMeasurePreserving.tendsto_ae).symm
  filter_upwards [hc] with k hk
  change x (P.S (a+c) (p.π (z,k))) = x (P.S a (p.π (Z.S c z,g⁻¹*k)))
  change p.π (Z.S c z,p.c c z*k) = P.S c (p.π (z,k)) at hk
  rw [P.add,← hk,show g⁻¹ = p.c c z by simp [g]]

end Bundle

end Katznelson.Lifting.Averaging
end
