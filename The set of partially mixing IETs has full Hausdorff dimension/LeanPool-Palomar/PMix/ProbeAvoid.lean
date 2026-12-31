module

public import PMix.ProbeToken
public import PMix.ChartTarget

/-! # Transport of null boundaries to both ends of a flow segment -/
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

variable {X : Type*} [MeasurableSpace X] (A : U.Admitted ω D δ)

namespace Admitted
variable {u : U.states ω} {b : ℕ → ℕ} {p : Plane} {t : ℝ}



variable {S : Set (Fin (n+2) × ℝ)} {k : ℕ → ℕ}
open PMix.Motion

theorem token_mass (u : U.states ω) (t : ℝ) (hs : MeasurableSet S) :
    volume.real (dispute (A.flow u t) ((A.Frame u).tokenP ⁻¹' S) ∩
      domain u.val.1.1 u.val.1.2) =
      (A.Frame u).area.real ((A.Frame u).fault ((A.Frame u).token ⁻¹' S) t) := by
  apply scan_loss (E := (A.Frame u).token ⁻¹' S) (read_area (A.Frame u))
    (A.flow_meas u t) (hs.preimage (A.Frame u).mtokenP) ((A.Frame u).v_area t) _
    (Eventually.of_forall (A.flow_read u t))
  exact Eventually.of_forall fun a ↦ by simp only [mem_preimage,(A.Frame u).token_read]

theorem token_avoid (t : ℝ)
    (hs : ((A.Frame u).area.map (A.Frame u).token) (frontier S) = 0) :
    ∀ᵐ p : Plane, p ∈ domain u.val.1.1 u.val.1.2 →
      (A.Frame u).tokenP p ∉ frontier S ∧ (A.Frame u).tokenP (A.flow u t p) ∉ frontier S := by
  let C := A.Frame u
  have hm : MeasurableSet (frontier S) := isClosed_frontier.measurableSet
  have h : ∀ᵐ a ∂C.area, C.token a ∉ frontier S := by
    rw [Measure.map_apply C.mtoken hm] at hs
    rw [ae_iff]
    simp only [not_not]
    exact hs
  apply (ae_restrict_iff' (domain_meas _ _)).mp
  change ∀ᵐ p ∂volume.restrict (domain (A.layout u).board.w (A.layout u).board.r), _
  rw [← (read_area C).map_eq]
  refine (ae_map_iff C.read_meas.aemeasurable
    ((hm.preimage C.mtokenP).compl.inter
      (hm.preimage (C.mtokenP.comp (A.flow_meas u t))).compl)).mpr ?_
  filter_upwards [h,(C.v_area t).quasiMeasurePreserving.ae h] with a ha hb
  simp only [mem_compl_iff,mem_preimage,Function.comp_apply]
  rw [A.flow_read u t a,C.token_read,C.token_read]
  exact ⟨ha,hb⟩

end Admitted
end PMix.Reversal.Atlas
