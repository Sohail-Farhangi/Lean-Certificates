module
public import Revision.AAErgo
public import Revision.AJSingle
public import Revision.AJPull

/-! The polynomial path system is jointly ergodic when its initial marginal is ergodic. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial Degree Clock
open scoped BoundedContinuousFunction ComplexConjugate
namespace Joining
namespace Law
variable {Z : Process} (J : Law Z)
theorem joint (h : Moments J) (he : Z.Ergodic) : J.plane.ergodic := by
  apply J.plane.ergodic_of
  intro A ha hi h1 h2
  obtain ⟨E,hE,hg⟩ := J.pullback h A ha (fun n => hi (b n))
  have hm (F : Set Z.Y) (hF : MeasurableSet F) (B : Set J.seq.Y)
      (hp : 0 < J.seq.μ B) (hb : ∀ᵐ z : J.seq.Y ∂J.seq.μ, z ∈ B ↔ z 0 ∈ F) : Z.Pos F := by
    refine ⟨hF,?_⟩
    rw [← (J.coord 0).measure_preimage hF.nullMeasurableSet]
    exact hp.trans_eq (measure_congr (show B =ᵐ[J.seq.μ] (fun z => z 0) ⁻¹' F from hb.mono
      (fun _ ht => propext ht)))
  obtain ⟨m,_,hp⟩ := he E Eᶜ (hm _ hE A h1 hg)
    (hm _ hE.compl Aᶜ h2 (hg.mono fun _ ht => not_congr ht))
  rw [← (J.coord 0).measure_preimage
    (hE.inter ((Z.mp m).measurable hE.compl)).nullMeasurableSet] at hp
  change 0 < J.seq.μ ((fun z : J.seq.Y => z 0) ⁻¹' (E ∩ Z.R m ⁻¹' Eᶜ)) at hp
  apply hp.ne'
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [hg, (J.plane.mp (m,0)).quasiMeasurePreserving.ae hg,
    J.at_constant h E hE m] with z hz ht hs
  exact fun hh => hh.2 (hs.mp (ht.mp ((hi _ _).mpr (hz.mpr hh.1))))
end Law
end Joining

end Katznelson.Lifting.Averaging
end
