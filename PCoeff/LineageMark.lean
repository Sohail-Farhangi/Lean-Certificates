module

public import PCoeff.LineageFront
public import PCoeff.LineageRear

/-! # Closing the geometric hypotheses from the limiting bundle histories -/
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
variable (U : Atlas n)

open PMix.Fixed PMix.Fixed.Tape PMix.Fixed.Beds
variable {ω : ℕ → Fin U.m} {δ : ℝ} {D : Settings U.mat}


theorem chart_transition (reg : Fit D δ U.initialHeight ω) (u v : U.states ω)
    (h : U.Link u.val v.val) :
    (U.chart u.val).z = U.mat u.val.2.2.1 *ᵥ ((u.val.2.1)⁻¹ • (U.chart v.val).z) := by
  have ht := congrArg total h.2.1
  rw [U.chart_rear reg u,U.chart_rear reg v,U.shadow_unit,total_smul,
    ← U.undo_shadow] at ht
  have he := eq_inv_of_mul_eq_one_left ht.symm
  have hn := right_ne_zero_of_mul_eq_one ht.symm
  rw [U.chart_pass h (U.name_zero u),Suspend.act,Suspend.unitVec,he,inv_inv,
    smul_inv_smul₀ hn]
  exact (Suspend.cancel (U.ch.cut.loop (U.label u.val.2.2.1).word) _).symm

def mark (nonflat : ¬Fixed.Order.Flat U.ch.row) (reg : Fit D δ U.initialHeight ω)
    (free : ∀ u : U.states ω, (U.chart u.val).free) : U.Admitted ω D δ where
  nonflat := nonflat
  reg := reg
  X u := U.chart u.val
  mz := (U.cont_z.comp continuous_subtype_val).measurable
  front := U.chart_front reg
  rear := U.chart_rear reg
  free := free
  step := U.chart_transition reg

end Atlas

end PMix.Lineage
