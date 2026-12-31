module

public import PCoeff.CavityCover
public import PCoeff.CavityCompress
public import PCoeff.FogEvent

/-! # The homogeneous small-product envelope -/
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
open Mosaic PMix.Fixed.Prism.Hinge.Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

namespace Cavity
variable {f g : Fin k → ℕ} {N₀ : ℕ}

open Dock Return PMix.Marker Radial


def compacted (p : Rows (Fin k)) (i : Fin k) (u : ℝ) :=
  {y : Space k × Space k | (∀ m, m ≠ i → position p.top (Pi.single m 1) i = 1) ∧
    |y.2 i| ≤ height p y.2 i ∧ ∀ m, m ≠ i →
      height p y.2 m * y.1 m ≤ u * (height p y.2 ⬝ᵥ y.1) ∧
      |y.2 m| * y.1 m ≤ u * (height p y.2 ⬝ᵥ y.1)}

theorem compacted_meas (p : Rows (Fin k)) (i : Fin k) (u : ℝ) :
    MeasurableSet (compacted p i u) := by
  have hr : Measurable (fun a : Space k × Space k ↦ row p a.2) :=
    (row p).continuous_of_finiteDimensional.measurable.comp measurable_snd
  have hx (m) : Measurable (fun y : Space k × Space k ↦ y.1 m) :=
    (measurable_pi_apply m).comp measurable_fst
  have hz (m) : Measurable (fun y : Space k × Space k ↦ |y.2 m|) :=
    by fun_prop
  have ha := (Sector.pairing_cont (H:=row p)).measurable
  simp only [compacted,ofPred_and,ofPred_forall]
  refine (MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦
    MeasurableSet.const _).inter ?_
  exact (measurableSet_le (hz i) ((measurable_pi_apply i).comp hr)).inter
    (MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦
      (measurableSet_le (((measurable_pi_apply m).comp hr).mul (hx m))
        (measurable_const.mul ha)).inter (measurableSet_le ((hz m).mul (hx m))
          (measurable_const.mul ha)))

end Cavity

end Strand

end Hinge

end Prism
end PMix.Fixed
