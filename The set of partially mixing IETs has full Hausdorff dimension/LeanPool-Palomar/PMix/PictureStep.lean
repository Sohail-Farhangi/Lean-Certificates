module

public import PMix.PictureJoint
public import PMix.PictureCarry

/-! # Joint law of intrinsic and original pairs at successive depths -/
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

theorem joint_step (h : U.Link u.val v.val) (hb : Tendsto (U.cell ω ∘ b) atTop (𝓝 u.val))
    (hb' : Tendsto (fun j ↦ U.cell ω (b j+1)) atTop (𝓝 v.val))
    (hj : Tendsto (fun j ↦ recordLaw U ω (b j) (k j)) atTop (𝓝 J))
    (hl : Tendsto (fun j ↦ recordLaw U ω (b j+1) (k j)) atTop (𝓝 L)) :
    MeasurePreserving (Prod.map (Return.pairMap (A.Frame u) (A.Frame v) u.val.2.1)
      (id : Plane → Plane)) (A.joint v L) (A.joint u J) := by
  have hm := A.both (b := fun j ↦ b j+1) (u := v) hb'
    (A.picture_limit (b := fun j ↦ b j+1) hl)
  have hc := A.retained_step h hb hb' hj hl
  have hf := ((A.returns h).pair_emb (A.Frame u) (A.Frame v)).measurable.prodMap
    (measurable_id (α := Plane))
  have hg := (A.joint_mp u J).comp hc
  have hp : MeasurePreserving (Prod.fst : Picture → Graph) L (L.map Prod.fst) :=
    ⟨measurable_fst,rfl⟩
  refine ⟨hf,?_⟩
  rw [joint,Measure.map_map hf (A.joint_mp v L).measurable]
  refine Eq.trans (Measure.map_congr ?_) hg.map_eq
  filter_upwards [hp.quasiMeasurePreserving.ae (A.carry_decode hm u)] with p h'
  exact Prod.ext h'.symm rfl

end Admitted
end PMix.Reversal.Atlas
