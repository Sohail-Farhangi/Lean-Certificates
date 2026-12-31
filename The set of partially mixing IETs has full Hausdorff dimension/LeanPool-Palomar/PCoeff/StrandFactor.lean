module

public import PCoeff.StrandCheap

/-! # Separated necessary inequalities for each terminal label -/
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


theorem Cheap.piece (hc : Cheap p w x z u) (hz : z ∈ cone p) (i : Fin k) :
    burden p w x z i ≤ u * (height p z ⬝ᵥ x) :=
  (Finset.single_le_sum (fun j _ ↦ burden_pos hz x w j) (Finset.mem_univ i)).trans hc.2.2.2

theorem Cheap.top (hc : Cheap p w x z u) (hp : p.Valid) (hx : ∀ j, 0 < x j)
    (hz : z ∈ cone p) (hi : i ≠ w) : Suspend.up p z i * x i ≤ u * (height p z ⬝ᵥ x) := by
  obtain ⟨B,C,hb,_⟩ := List.eq_append_cons_of_mem (hp.2.2 w).2
  have h : End p w B C := ⟨hp,hc.1,hb⟩
  apply le_trans _ (hc.piece hz i)
  rw [burden,full_loss _ hx (h.top_tip hx hi)]
  exact le_add_of_nonneg_right (mul_nonneg (hz.2 i) measureReal_nonneg)

end Strand

end Hinge

end Prism
end PMix.Fixed
