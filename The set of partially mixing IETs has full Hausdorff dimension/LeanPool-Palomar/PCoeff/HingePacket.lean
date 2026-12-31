module

public import PCoeff.HingePicks
public import PCoeff.HingeCore

/-! # A homogeneous event for the long one-lap comparison -/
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

open PMix.Fixed.Clock Traverse.Twins
variable {u d b' : ℝ} {i j o : Fin k}

open Prism.Hinge
variable {w : Fin k} {R δ : ℝ} {D E : Port r A J p}

open Prism
variable {B σ T : ℝ}


def packet (p : Rows (Fin k)) (i j w : Fin k) (d δ u : ℝ) :=
  {a : Space k × Space k | 0 < ∑ m, a.2 m ∧
    d * total p a.2 ≤ height p a.2 w ∧ a.1 i ≤ δ * a.1 w ∧
    (∀ o, o ≠ j → a.1 i ≤ a.1 o) ∧
    (1-u) * pairing (row p) a.1 a.2 ≤ core i w a.1 a.2 - |a.2 j| * a.1 i}

theorem packet_meas (p : Rows (Fin k)) (i j w : Fin k) (d δ u : ℝ) :
    MeasurableSet (packet p i j w d δ u) := by
  have ht : Measurable (fun a : Space k × Space k ↦ total p a.2) := (total p).continuous_of_finiteDimensional.measurable.comp
    measurable_snd
  have hr : Measurable (fun a : Space k × Space k ↦ row p a.2) := (row p).continuous_of_finiteDimensional.measurable.comp
    measurable_snd
  have ha : Measurable (fun a : Space k × Space k ↦ pairing (row p) a.1 a.2) :=
    pairing_cont.measurable
  have hx (o) : Measurable (fun a : Space k × Space k ↦ a.1 o) :=
    (measurable_pi_apply o).comp measurable_fst
  have hz (o) : Measurable (fun a : Space k × Space k ↦ a.2 o) :=
    (measurable_pi_apply o).comp measurable_snd
  unfold packet
  simp only [ofPred_and,ofPred_forall]
  refine (measurableSet_lt measurable_const (Finset.measurable_fun_sum _ (fun m _ ↦ hz m))).inter
    ((measurableSet_le (measurable_const.mul ht) ((measurable_pi_apply w).comp hr)).inter
      ((measurableSet_le (hx i) (measurable_const.mul (hx w))).inter
        ((MeasurableSet.iInter fun o ↦ MeasurableSet.iInter fun _ ↦ measurableSet_le (hx i) (hx o)).inter
          (measurableSet_le (measurable_const.mul ha) ?_))))
  exact (((hx w).mul (hz i)).sub ((hx i).mul (hz w))).sub ((continuous_abs.measurable.comp (hz j)).mul (hx i))

end Dock
end PMix.Fixed
