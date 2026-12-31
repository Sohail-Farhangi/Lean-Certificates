module

public import PCoeff.CavityCover
public import PCoeff.TrailHold

/-! # Every free coordinate appears in the distinguished prefix -/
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


theorem free (L : Fan p i j w) (hi : m ≠ i) (hj : m ≠ j) (hw : m ≠ w) :
    position p.top (Pi.single m 1) i = 1 := by
  obtain ⟨A,hA⟩ := L.tail
  have hn := L.valid.1
  have hm := (L.valid.2.2 m).1
  rw [hA] at hn hm ⊢
  have ht : m ∈ A := (List.mem_append.mp hm).resolve_right (by simp [hi,hj,hw])
  rw [suffix_position hn,spanLen,← List.sum_toFinset _ (List.nodup_append.mp hn).1]
  simp [Pi.single_apply,ht]

end Cavity

end Strand

end Hinge

end Prism
end PMix.Fixed
