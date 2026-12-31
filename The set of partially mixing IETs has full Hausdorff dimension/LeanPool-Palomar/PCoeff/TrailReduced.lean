module

public import PCoeff.TrailVolume
public import PCoeff.TrailSide

/-! # The saving available from a single crossing flag -/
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


def channels (A B : List (Fin k)) (R : ℝ) (f : Fin k → ℕ) :=
  {z ∈ chest (shortSide R f) | ∀ m, 0 < f m →
    |position A z m| ≤ shortSide R f m ∧ |position B z m| ≤ shortSide R f m}

def sector (p : Rows (Fin k)) (R : ℝ) (f : Fin k → ℕ) :=
  chest (longSide f) ×ˢ channels p.top p.bottom R f

theorem reduced_volume (hr : 0 ≤ R) (hn : N₀ + f j ≤ f m)
    (h : position A (Pi.single j 1) m = 1)
    (Z : Set (Fin k → ℝ)) (hz : Z ⊆ chest (shortSide R f))
    (he : ∀ z ∈ Z, |position A z m| ≤ shortSide R f m) :
    volume (chest (longSide f) ×ˢ Z) ≤ ENNReal.ofReal ((8*R)^k*(1/2:ℝ)^N₀) := by
  have hsub : flipFlag A m j '' Z ⊆ chest (narrowSide R f j N₀) := by
    rintro _ ⟨z,hz',rfl⟩
    rw [chest_in]
    intro i
    rw [flip_at]
    split
    next h' =>
      subst i
      rw [abs_neg]
      exact (he _ hz').trans (smaller hn hr)
    next h' =>
      simpa only [narrowSide,ite_eq_right h',mul_one] using chest_in.mp (hz hz') i
  rw [← narrow_volume hr f j N₀,Measure.volume_eq_prod,Measure.prod_prod,Measure.prod_prod,
    ← flip_volume h Z]
  exact mul_le_mul_of_nonneg_left (measure_mono hsub) bot_le

end Strand

end Hinge

end Prism
end PMix.Fixed
