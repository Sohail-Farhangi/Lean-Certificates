module

public import PMix.PictureExact

/-! # Joint measure of an intrinsic pair and the original pair -/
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



variable {k : ℕ → ℕ} {v : U.states ω} {J L : ProbabilityMeasure Picture}

def joint (u : U.states ω) (J : ProbabilityMeasure Picture) :=
  (J : Measure Picture).map (Prod.map (A.Frame u).decode (id : Plane → Plane))

theorem joint_mp (u : U.states ω) (J : ProbabilityMeasure Picture) :
    MeasurePreserving (Prod.map (A.Frame u).decode (id : Plane → Plane)) J (A.joint u J) :=
  ⟨(A.Frame u).mdecode.prodMap measurable_id,rfl⟩

theorem joint_first (u : U.states ω) (J : ProbabilityMeasure Picture) :
    MeasurePreserving Prod.fst (A.joint u J) (A.intrinsic u (J.map Prod.fst)) := by
  refine ⟨measurable_fst,?_⟩
  rw [joint,Measure.map_map measurable_fst (A.joint_mp u J).measurable,intrinsic]
  change _ = ((J : Measure Picture).map Prod.fst).map _
  rw [Measure.map_map (A.Frame u).mdecode measurable_fst]
  rfl

theorem joint_old (u : U.states ω) (J : ProbabilityMeasure Picture) :
    MeasurePreserving Prod.snd (A.joint u J) (J.map Prod.snd : Measure Plane) := by
  refine ⟨measurable_snd,?_⟩
  rw [joint,Measure.map_map measurable_snd (A.joint_mp u J).measurable]
  rfl

end Admitted
end PMix.Reversal.Atlas
