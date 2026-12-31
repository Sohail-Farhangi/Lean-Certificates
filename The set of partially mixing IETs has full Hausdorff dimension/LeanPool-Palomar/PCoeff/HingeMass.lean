module

public import PCoeff.HingeLoop

/-! # Prefix lengths in the one-lap good set -/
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


open Mosaic

theorem clip_mass (ha : 0 ≤ a) (hb : a ≤ b) (hc : b ≤ c) :
    mass (Ico a c) b = b-a := by
  rw [mass,share,Ico_inter_Ico,max_eq_left ha,min_eq_right hc,
    measureReal_def,Real.volume_Ico,ENNReal.toReal_ofReal (sub_nonneg.mpr hb)]

theorem early (h : b ≤ a) : mass (Ico a c) b = 0 := by
  have hh : Ico a c ∩ Ico 0 b = ∅ := eq_empty_of_forall_notMem fun _ ht ↦
    ht.2.2.not_ge (h.trans ht.1.1)
  rw [mass,share,hh,measureReal_empty]

theorem prefix_tip (hx : ∀ i, 0 < x i) (h : j ∈ U) :
    tip (U++V) x j ≤ spanLen U x := by
  rw [tip,position_in _ _ h]
  exact Shape.tip0 h fun i ↦ (hx i).le

theorem Loop.others (L : Loop p i w) (hx : ∀ m, 0 < x m) (hj : j ≠ w) :
    tip p.top x j ≤ position p.top x w := by
  obtain ⟨A,ha⟩ := L.top
  have hu := L.valid.1
  have ht := (L.valid.2.2 j).1
  rw [ha] at hu ht ⊢
  rw [suffix_position hu]
  exact prefix_tip hx ((List.mem_append.mp ht).resolve_right (by simp [hj]))

theorem Loop.others' (L : Loop p i w) (hx : ∀ m, 0 < x m) (hj : j ≠ w) (hi : j ≠ i) :
    tip p.bottom x j ≤ position p.bottom x w := by
  obtain ⟨B,hb⟩ := L.bottom
  have hu := L.valid.2.1
  have ht := (L.valid.2.2 j).2
  rw [hb] at hu ht ⊢
  rw [suffix_position hu]
  exact prefix_tip hx ((List.mem_append.mp ht).resolve_right (by simp [hj,hi]))

end Hinge

end Prism
end PMix.Fixed
