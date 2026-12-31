module

public import PCoeff.DockKac
public import PCoeff.TwinMove

/-! # The event with two unconstrained widths and a compact height ratio -/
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


def balanced (p : Rows (Fin k)) (d : ℝ) (z : Space k) :=
  ∀ i, d * total p z ≤ height p z i

def twins (p : Rows (Fin k)) (i j : Fin k) (d u : ℝ) :=
  {a : Space k × Space k | balanced p d a.2 ∧
    ∀ o, o ≠ i → o ≠ j → a.1 o ≤ u * a.1 i}

theorem balanced_smul (p : Rows (Fin k)) (z : Space k) (d : ℝ) {c : ℝ} (hc : 0 < c) :
    balanced p d (c • z) ↔ balanced p d z := by
  unfold balanced
  apply forall_congr'
  intro i
  change d * total p _ ≤ row p _ _ ↔ d * total p z ≤ row p _ _
  rw [map_smul,map_smul,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_left_comm d,
    mul_le_mul_iff_right₀ hc]

theorem twins_event (p : Rows (Fin k)) (i j : Fin k) (d u : ℝ) :
    Event (twins p i j d u) := by
  constructor
  · have hh : MeasurableSet {a : Space k × Space k | balanced p d a.2} := by
      unfold balanced
      rw [ofPred_forall]
      exact MeasurableSet.iInter fun i ↦ measurableSet_le
        (measurable_const.mul ((total p).continuous_of_finiteDimensional.measurable.comp measurable_snd))
        ((measurable_pi_apply i).comp ((row p).continuous_of_finiteDimensional.measurable.comp
          measurable_snd))
    refine hh.inter (s₂:={a : Space k × Space k | ∀ o, o ≠ i → o ≠ j → a.1 o ≤ u * a.1 i}) ?_
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun o ↦ MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_le ((measurable_pi_apply o).comp measurable_fst)
        (measurable_const.mul ((measurable_pi_apply i).comp measurable_fst))
  intro x z s t hs ht
  simp only [twins,mem_ofPred_eq,balanced_smul _ _ _ ht,Pi.smul_apply,smul_eq_mul,
    mul_left_comm u s,mul_le_mul_iff_right₀ hs]

end Dock
end PMix.Fixed
