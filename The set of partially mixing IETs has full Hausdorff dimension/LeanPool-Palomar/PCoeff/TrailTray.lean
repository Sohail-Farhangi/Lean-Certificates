module

public import PCoeff.TrailMark
public import PCoeff.TrailHeap

/-! # A finite-volume envelope for unequal widths -/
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

variable {R : ℝ}

variable {S : Finset (Fin k)}

variable {f : Fin k → ℕ} {N₀ : ℕ}


def constraint (p : Rows (Fin k)) (x z : Fin k → ℝ) (R : ℝ) (i : Fin k) :=
  |z i| * max 1 |x i| ≤ R ∧ |position p.top z i| * max 1 |x i| ≤ R ∧
    |position p.bottom z i| * max 1 |x i| ≤ R

def tray (p : Rows (Fin k)) (R : ℝ) :=
  {a : (Fin k → ℝ) × (Fin k → ℝ) |
    (∃ i, |a.1 i| ≤ 1) ∧ ∀ i, constraint p a.1 a.2 R i}

theorem tray_meas (p : Rows (Fin k)) (R : ℝ) : MeasurableSet (tray p R) := by
  have hm (i : Fin k) : Measurable (fun a : (Fin k → ℝ) × (Fin k → ℝ) ↦ |a.1 i|) :=
    ((continuous_apply i).comp continuous_fst).abs.measurable
  have hz (i : Fin k) : Measurable (fun a : (Fin k → ℝ) × (Fin k → ℝ) ↦ |a.2 i|) :=
    ((continuous_apply i).comp continuous_snd).abs.measurable
  have hh (A : List (Fin k)) (i : Fin k) :
      Measurable (fun a : (Fin k → ℝ) × (Fin k → ℝ) ↦ |position A a.2 i|) :=
    ((readFlag A i).continuous_of_finiteDimensional.comp continuous_snd).abs.measurable
  simp only [tray,constraint,ofPred_and,ofPred_exists,ofPred_forall]
  refine (MeasurableSet.iUnion fun i ↦ measurableSet_le (hm i) measurable_const).inter
    (MeasurableSet.iInter fun i ↦ ?_)
  have he := (measurable_const (a:=(1:ℝ))).max (hm i)
  exact (measurableSet_le ((hz i).mul he) measurable_const).inter
    ((measurableSet_le ((hh p.top i).mul he) measurable_const).inter
      (measurableSet_le ((hh p.bottom i).mul he) measurable_const))

end Strand

end Hinge

end Prism
end PMix.Fixed
