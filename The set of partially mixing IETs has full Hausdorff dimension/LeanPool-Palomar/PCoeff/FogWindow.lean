module

public import PCoeff.FogBox
public import PCoeff.StrandCost

/-! # A measurable target for bounded width ratios -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

namespace Strand
open Mosaic Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

open Dock Return PMix.Marker Radial
variable {R : ℝ} {E J : List (Arrow (Fin k))} {H : Block p E J 1}


def duel (p : Rows (Fin k)) (i j : Fin k) (z : Space k) :=
  min (Suspend.up p z i) (Suspend.up p z j) + min (dn p z i) (dn p z j)

def bounded (p : Rows (Fin k)) (w : Fin k) (R u : ℝ) :=
  {a : Space k × Space k |
    (∀ j, a.1 w ≤ R * a.1 j ∧ a.1 j ≤ R * a.1 w) ∧
    ∀ i j, i ≠ j → duel p i j a.2 * a.1 w ≤ R*u*(height p a.2 ⬝ᵥ a.1)}

theorem duel_cont (p : Rows (Fin k)) (i j : Fin k) : Continuous (duel p i j) :=
  (((readFlag p.top i).continuous_of_finiteDimensional).min
    (readFlag p.top j).continuous_of_finiteDimensional).add
    (((readFlag p.bottom i).continuous_of_finiteDimensional.neg).min
      (readFlag p.bottom j).continuous_of_finiteDimensional.neg)

theorem bounded_meas (p : Rows (Fin k)) (w : Fin k) (R u : ℝ) :
    MeasurableSet (bounded p w R u) := by
  have hx (i : Fin k) : Measurable (fun a : Space k × Space k ↦ a.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  simp only [bounded,ofPred_and,ofPred_forall]
  exact (MeasurableSet.iInter fun j ↦ (measurableSet_le (hx w)
    (measurable_const.mul (hx j))).inter (measurableSet_le (hx j)
    (measurable_const.mul (hx w)))).inter (MeasurableSet.iInter fun i ↦
    MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
    measurableSet_le (((duel_cont p i j).measurable.comp measurable_snd).mul (hx w))
      (measurable_const.mul (Sector.pairing_cont (H:=row p)).measurable))

end Strand

end Hinge

end Prism
end PMix.Fixed
