module

public import PCoeff.Exceptional
public import PCoeff.RoofMoment

/-! # The pressure gauge of a marked positive cut -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Return
open PMix.Rauzy Pressure Matrix Finset Real
open scoped Matrix
variable {k N n m : ℕ} {r p : Rows (Fin k)} {A J l v : List (Arrow (Fin k))}

variable (C : Cut r A J)

open Radial Radial.Upper PMix.SectionMap
variable {x y z : Space k}


structure Margin (r : Rows (Fin k)) (A J : List (Arrow (Fin k))) (a : ℝ) : Prop where
  nn : 0 ≤ a
  lt : a < k
  sum : integrableAt r A J a
  small : dimH (exceptional r A J) ≤ ENNReal.ofReal (Section.rhs (k:=k) a)

include C in
theorem Cut.margins :
    ∀ᶠ σ in 𝓝[>] (0:ℝ), Margin r A J (k-σ) := by
  obtain ⟨δ,hδ,_,h⟩ := C.ex_dim
  have hk := zero_lt_one.trans C.large
  filter_upwards [C.margin,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hk),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)] with σ hu h₁ h₂ h₃
  refine ⟨sub_nonneg.mpr (le_of_lt h₂),sub_lt_self _ h₁,hu,
    h.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  unfold Section.rhs
  change σ < δ at h₃
  linarith

variable {a : ℝ}

def gauge (C : Cut r A J) (M : Margin r A J a) : Gauge (Gaps r A J) where
  roof := roof
  z := log (k:ℝ)
  a := a
  b := k
  d := log (Speed.length A)
  zpos := C.log_pos
  apos := M.nn
  ab := M.lt
  dpos := C.loss_nn
  unit := roof_zero
  large _ := C.linear
  add u w := (C.add u w).1
  loss u w := (C.add u w).2
  moment := M.sum

end Return

end PMix.Fixed
