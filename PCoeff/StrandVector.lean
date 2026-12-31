module

public import PCoeff.StrandCompare

/-! # Replacing an absolute return by an explicit column multiple -/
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


theorem column (h : Walk p l q) (hp : p.Valid)
    (hm : multiple q (undo l v) w) :
    ∃ c : ℝ, 1 ≤ c ∧ height p v = height p (c • (product ℝ l *ᵥ Pi.single w 1)) := by
  obtain ⟨m,hm,hv⟩ := hm
  have hh : height q (undo l v - (m:ℝ) • Pi.single w 1) = 0 := by
    change row q _ = 0
    rw [map_sub,map_smul,sub_eq_zero]
    exact hv
  have he := ker_walk h hp hh
  rw [mulVec_sub,mulVec_smul,cancel h] at he
  change row p _ = 0 at he
  rw [map_sub,sub_eq_zero] at he
  exact ⟨m,by exact_mod_cast (show 1 ≤ m from hm),he⟩

theorem good_eq (p : Rows (Fin k)) (x : Fin k → ℝ) (s : ℝ) (he : height p v = height p y) :
    good p x v s = good p x y s := by
  have hh : row p v = row p y := he
  ext t
  change (_ ∧ _ ∧ ∃ U, _ ∧ _ ∧ row p (_ - v) = 0) ↔
    (_ ∧ _ ∧ ∃ U, _ ∧ _ ∧ row p (_ - y) = 0)
  simp only [map_sub,hh]

end Strand

end Hinge

end Prism
end PMix.Fixed
