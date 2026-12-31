module

public import PCoeff.DescentApproach
public import PCoeff.WheelLift

/-! # No positive subtractive algorithm with the first coordinate bounded below -/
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

namespace Descent
variable {S : Finset (Fin k)} {R : Rows (Fin k) → (Fin k → ℝ) → Prop}

namespace Cycle
open Wheel
variable {P Q J : List (Fin k)}


theorem euclid {F : ℝ → ℝ → Prop} {δ : ℝ} (hd : 0 < δ)
    (hne : ∃ a b, F a b) (hpos : ∀ a b, F a b → δ ≤ a ∧ 0 < b)
    (hm : ∀ a b, F a b → F (a-b) b ∨ F a (b-a)) : False := by
  let K := {b | ∃ a, F a b}
  have hn : K.Nonempty := by
    obtain ⟨a,b,h⟩ := hne
    exact ⟨b,a,h⟩
  have hb : BddBelow K := by
    refine ⟨0,?_⟩
    rintro b ⟨a,h⟩
    exact (hpos _ _ h).2.le
  obtain ⟨b,⟨a,h⟩,ht⟩ := exists_lt_of_csInf_lt hn (lt_add_of_pos_right (sInf K) hd)
  let L := {x | F x b}
  have hl : L.Nonempty := ⟨a,h⟩
  have hL : BddBelow L := ⟨δ,fun _ hx ↦ (hpos _ _ hx).1⟩
  obtain ⟨x,hx,hx'⟩ := exists_lt_of_csInf_lt hl
    (lt_add_of_pos_right (sInf L) (hpos _ _ h).2)
  rcases hm _ _ hx with h' | h'
  · have hh : sInf L ≤ x-b := csInf_le hL h'
    linarith only [hh,hx']
  have hh : sInf K ≤ b-x := csInf_le hb ⟨x,h'⟩
  linarith only [hh,ht,(hpos _ _ hx).1]

end Cycle

end Descent

end Strand

end Hinge

end Prism
end PMix.Fixed
