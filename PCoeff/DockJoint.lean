module

public import PCoeff.ShellReturn

/-! # Converting arbitrary countable sums to probabilities without finiteness assumptions -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Dock
open PMix.Rauzy Return PMix.Marker Suspend Radial Matrix
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {A J l v t b : List (Arrow (Fin k))} {x y z : Space k}
  {g : Gaps r A J} {F G : Set (Space k × Space k)}

open Sector
variable {a : Space k × Space k} {P : Space k × Space k → ℝ}


def normalizer (r : Rows (Fin k)) (A J : List (Arrow (Fin k))) :=
  volume (rawLift r A J univ)

theorem norm_good (C : Return.Cut r A J) (hs : Standard r) :
    0 < normalizer r A J ∧ normalizer r A J < ∞ :=
  ENNReal.toReal_pos_iff.mp (raw_constant C hs)

theorem single_mass (C : Return.Cut r A J) (hs : Standard r) (hf : MeasurableSet F) :
    volume (rawLift r A J F) = normalizer r A J * pairedLaw r A J F := by
  have he (G : Set (Space k × Space k)) (hg : MeasurableSet G) :
      volume (rawLift r A J G) = Shell.factor k * rawJoint r A J G :=
    Shell.area_formula (breadth_patch C) (inlet_patch C hs) (return_positive C hs) C.ne.out hg
  have ht := ENNReal.toReal_pos_iff.mp (raw_pos C hs)
  rw [he F hf,normalizer,he _ MeasurableSet.univ,pairedLaw,law,Measure.smul_apply,
    smul_eq_mul,mul_assoc,← mul_assoc (rawJoint r A J univ),
    ENNReal.mul_inv_cancel ht.1.ne' ht.2.ne,one_mul]

end Dock
end PMix.Fixed
