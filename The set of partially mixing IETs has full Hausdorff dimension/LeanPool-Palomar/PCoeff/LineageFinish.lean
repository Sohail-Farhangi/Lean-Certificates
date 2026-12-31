module

public import PCoeff.LineageProduct
public import PCoeff.LineageAvoid

/-! # Fixed-coefficient mixing on an admissible window-avoiding atlas -/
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


set_option synthInstance.maxSize 4096

theorem finish_channels : A.Finish A.chain.channels := by
  intro u L b k π v
  change offLaw L = (L : Measure Picture) Depth.apart • μ.prod μ
  rw [A.off_factor v,A.off_uniform v,Measure.prod_smul_left]

theorem partial_mixing {a : ℝ} (ha : 0 < a)
    (hs : a < Defect.Room.fine (n+2) U.ch.eps) (hh : A.Avoids a) :
    PM (exchange U.docket.π (U.docket.strip (U.parameter ω))) a :=
  A.pm_of_view ha (A.bounded hh hs) A.chain.channels_diffuse A.finish_channels

end Admitted

end Atlas

end PMix.Lineage
