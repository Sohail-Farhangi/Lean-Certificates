module

public import PCoeff.LineageAdmitted

/-! # Rescaled frames of an admissible history -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Lineage

open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy PMix.SectionMap Matrix
open PMix.Fixed.Peak PMix.Fixed.Clock PMix.Fixed.Radial.Plant PMix.Fixed.Return
open scoped Matrix
variable {n : ℕ}

namespace Atlas
open PMix.Fixed PMix.Fixed.Fabric
variable {U : Atlas n} {ω : ℕ → Fin U.m} {δ : ℝ} {D : Settings U.mat}
namespace Admitted
variable (A : U.Admitted ω D δ)


def Frame (u : U.states ω) : Sheet (n+2) :=
  let H := (U.ch.room (A.X u).front (A.X u).rear).choose_spec.1
  make (m := U.ch.label) (p := U.ch.row) (x := u.val.1.1) (z := (A.X u).z)
    ⟨H.pos,H.small,(A.distinct u).1,H.high,H.deep⟩

theorem roof (u : U.states ω) : (A.Frame u).r = u.val.1.2 := by
  rw [A.rear]
  exact funext fun i ↦ (Defect.height_roof _ _ _).symm

include A in
theorem separated (u : U.states ω) : Edge.Separated U.ch.row u.val.1.2 := by
  rw [A.rear]
  exact A.free u

theorem returns {u v : U.states ω} (h : U.Link u.val v.val) :
    Route (A.Frame u) (A.Frame v) u.val.2.1 (u.val.2.1)⁻¹ := by
  have hp := (A.ratio u).1
  refine ⟨hp,inv_pos.mpr hp,U.pulse u.val.2.2.1,
    U.ch.cut.loop (U.label u.val.2.2.1).word,?_,A.step _ _ h⟩
  exact (U.ch.cut.loop (U.label u.val.2.2.1).word).width_iff.mpr ⟨fun i ↦ mul_pos hp ((A.Frame v).pos i),h.1⟩

end Admitted

end Atlas

end PMix.Lineage
