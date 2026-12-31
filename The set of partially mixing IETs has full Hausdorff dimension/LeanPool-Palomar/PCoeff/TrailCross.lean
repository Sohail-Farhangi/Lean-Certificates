module

public import PCoeff.TrailSum
public import PCoeff.TrailHidden

/-! # A proper nonempty set has a crossing flag -/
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


theorem crossing_flag (hp : p.Valid) (ho : (interior (cone p)).Nonempty)
    (hs : S.Nonempty) (hi : i ∉ S) :
    ∃ m ∈ S, ∃ j ∉ S, position p.top (Pi.single j 1) m = 1 ∨
      position p.bottom (Pi.single j 1) m = 1 := by
  by_contra! h
  have ht : hidden p.top S := fun a ha b hb ↦ (h a ha b hb).1
  have hv : hidden p.bottom S := fun a ha b hb ↦ (h a ha b hb).2
  obtain ⟨a,ha⟩ := ht.block hp.1 (fun m ↦ (hp.2.2 m).1) hi
  obtain ⟨b,hb⟩ := hv.block hp.2.1 (fun m ↦ (hp.2.2 m).2) hi
  apply no_flat_sum ho hs
  intro y hy
  have hm : 0 ≤ position p.top y a := hy.1 a
  have hn : 0 ≤ -position p.bottom y b := hy.2 b
  linarith only [hm,hn,ha y,hb y]

end Strand

end Hinge

end Prism
end PMix.Fixed
