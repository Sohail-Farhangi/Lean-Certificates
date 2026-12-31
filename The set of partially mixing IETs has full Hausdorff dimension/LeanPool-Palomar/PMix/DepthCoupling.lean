module

public import PMix.DepthGap
public import PMix.TileDiagonal
public import PMix.DepthAttain

/-! # Restricting the original pair while retaining a central source -/
@[expose] public section
noncomputable section
namespace PMix.Reversal.Atlas
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.L.m} {δ : ℝ} {D : Settings U.family.A}

open MeasureTheory PMix.Zip
open PMix.Slicing
open PMix.Components PMix.Variation PMix.Observation ProbabilityTheory
open scoped ProbabilityTheory

open Admitted PMix.Back
variable (A : U.Admitted ω D δ)

set_option synthInstance.maxSize 4096


namespace Depth
variable (z : Depth U ω)

variable {A z} {ρ : CouplingSpace} {t : ℝ}

def Centered.coupling (h : z.Centered A t ρ) :
    PastCoupling (z.C A 0).area ρ (z.gap A t) where
  θ := ProbabilityMeasure.map (⟨_,z.prob_law A 0⟩ : ProbabilityMeasure ((z.C A 0).Pair × Plane)) (z.memory A)
  src := by
    refine ⟨measurable_fst,?_⟩
    change ((z.law A 0).map (z.memory A)).map Prod.fst = _
    rw [Measure.map_map measurable_fst (z.mmemory A),h.source.map_eq]
  old := by
    refine ⟨measurable_snd,?_⟩
    change ((z.law A 0).map (z.memory A)).map Prod.snd = _
    rw [Measure.map_map measurable_snd (z.mmemory A),← h.old]
    exact (A.joint_old (z.state 0) (z.frameAt 0).2).map_eq
  measurable := z.mgap A t

theorem Centered.ae_graph (h : z.Centered A t ρ) :
    ∀ᵐ p ∂z.law A 0, p.1.2 = (z.C A 0).V.move t p.1.1 := by
  have : MeasurableEq (z.C A 0).Points := (z.C A 0).measurable_eq
  have hp : ∀ᵐ q ∂A.intrinsic (z.state 0) ((z.frameAt 0).2.map Prod.fst),
      q.2 = (z.C A 0).V.move t q.1 := by
    rw [← h.graph.map_eq]
    exact (ae_map_iff h.graph.measurable.aemeasurable
      (measurableSet_eq_fun measurable_snd (((z.C A 0).vertical_meas t).comp measurable_fst))).mpr
        (.of_forall fun _ ↦ rfl)
  exact (A.joint_first _ _).quasiMeasurePreserving.ae hp

end Depth
end PMix.Reversal.Atlas
