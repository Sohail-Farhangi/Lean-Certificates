module

public import PCoeff.HingeCore
public import PCoeff.ConeBulk

/-! # Three terminal labels and the heights of their two main intervals -/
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

structure Fan (p : Rows (Fin k)) (i j w : Fin k)  : Prop extends Loop p i w where
  tail : ∃ U, p.top = U ++ [i,j,w]

theorem Fan.apart (L : Fan p i j w) : i ≠ j ∧ w ≠ j := by
  obtain ⟨U,hu⟩ := L.tail
  have h := L.valid.1
  rw [hu] at h
  have hh := (List.nodup_append.mp h).2.1
  simp only [List.nodup_cons,List.mem_cons,not_or] at hh
  exact ⟨hh.1.1,Ne.symm hh.2.1.1⟩

theorem Loop.height_w (L : Loop p i w) (z : Fin k → ℝ) : height p z w = z i := by
  have hh := L.jump z
  rw [height_eq,Suspend.up,dn]
  unfold Rows.jump at hh
  linarith

theorem Fan.height_i (L : Fan p i j w) (z : Fin k → ℝ) : height p z i = -z w - z j := by
  obtain ⟨U,hu⟩ := L.tail
  have h := L.valid.1
  have ht := spanLen_full h (fun o ↦ (L.valid.2.2 o).1) z
  have hb := L.toLoop.bot_end z
  rw [hu,spanLen_append] at ht
  rw [hu] at h
  rw [height_eq,Suspend.up,dn,hu,suffix_position h]
  simp only [spanLen,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at ht ⊢
  unfold tip at hb
  linarith

end Hinge

end Prism
end PMix.Fixed
