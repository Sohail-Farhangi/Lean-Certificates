module

public import PCoeff.FabricCalibrate
public import PCoeff.DefectPassages

/-! # Same-floor events are measurable and have a common clock -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Fabric
open PMix.Rauzy PMix.Sectors PMix.Zip Suspend
variable {k : ℕ} {p : Rows (Fin k)} {i j : Fin k} {x z : Fin k → ℝ}
  {d g t u y : ℝ} {A : List (Fin k)}

namespace Sheet
variable (B : Sheet k)


open PMix.Fixed.Clock Edge
def label (p : B.Points) := p.val.1.val.1
def ht (p : B.Points) := p.val.2
def absc (p : B.Points) := (B.top p.val.1).val
def aligned (t : ℝ) := {p : B.Points |
  B.label (B.V.move t p) = B.label p ∧ B.ht (B.V.move t p) = B.ht p}

theorem mlabel : Measurable B.label := measurable_subtype_coe.fst.subtype_coe.fst
theorem mht : Measurable B.ht := measurable_subtype_coe.snd
theorem maligned (t : ℝ) : MeasurableSet (B.aligned t) :=
  (measurableSet_eq_fun (B.mlabel.comp (B.vertical_meas t)) B.mlabel).inter
    (measurableSet_eq_fun (B.mht.comp (B.vertical_meas t)) B.mht)

theorem timed {p : B.Points} (ht : 0 ≤ t) (h : p ∈ B.aligned t) :
    ∃ w, follows B.row B.w w (B.absc p) (B.absc (B.V.move t p)) ∧
      cost (height B.row B.z) w = t := by
  obtain ⟨N,hN⟩ := exists_nat_gt (t/B.d)
  refine B.floor.passages (B.top p.val.1).property (B.top (B.V.move t p).val.1).property
    (fun i ↦ by rw [Defect.height_roof]; exact B.large i)
    ht ((div_lt_iff₀ B.room.pos).mp hN) ?_
  apply (B.V.move (B.ht p)).injective
  rw [B.up,B.up,zero_add,add_comm,← B.up]
  change B.V.move t (B.put _ p.val.2) = _
  rw [absc,B.put_inside,← h.2]
  exact (B.put_inside _).symm

end Sheet

end Fabric

end PMix.Fixed
