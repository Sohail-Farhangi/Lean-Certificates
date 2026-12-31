module

public import PMix.ChartArea
public import PMix.ChartDispute

/-! # The exact change-of-coordinates formula on the limiting surface -/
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



theorem flow_meas (u : U.states ω) (t : ℝ) : Measurable (A.flow u t) :=
  (A.Frame u).read_meas.comp (((A.Frame u).vertical_meas t).comp (Return.mput _))

theorem flow_read (u : U.states ω) (t : ℝ) (a : (A.Frame u).Points) :
    A.flow u t ((A.Frame u).read a) = (A.Frame u).read ((A.Frame u).V.move t a) := by
  have h : (A.Frame u).put ((A.Frame u).read a).1 ((A.Frame u).read a).2 = a :=
    (A.Frame u).put_inside a
  rw [flow,h]

def target (u : U.states ω) (i : Fin (n+2)) :=
  (A.Frame u).read ⁻¹' sliceAt u.val.1.1 i (δ/6)

theorem limit_mass (u : U.states ω) (t : ℝ) (i : Fin (n+2)) :
    volume.real (dispute (A.flow u t) (sliceAt u.val.1.1 i (δ/6)) ∩
      domain u.val.1.1 u.val.1.2) =
    (A.Frame u).area.real ((A.Frame u).fault (A.target u i) t) :=
  scan_loss (E := A.target u i) (read_area (A.Frame u)) (A.flow_meas u t)
    (slice_meas _ _ _) ((A.Frame u).v_area t) (Eventually.of_forall fun _ ↦ Iff.rfl)
    (Eventually.of_forall (A.flow_read u t))

end Admitted
end PMix.Reversal.Atlas
