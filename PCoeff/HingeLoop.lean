module

public import PCoeff.RegionWord
public import PCoeff.MosaicWeight

/-! # A pair of labels carrying a single-winner loop -/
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

structure Loop (p : Rows (Fin k)) (i w : Fin k) : Prop where
  valid : p.Valid
  top : ∃ A, p.top = A ++ [w]
  bottom : ∃ B, p.bottom = B ++ [w,i]

theorem Loop.ne (L : Loop p i w) : i ≠ w := by
  obtain ⟨B,hb⟩ := L.bottom
  have h := L.valid.2.1
  rw [hb] at h
  exact fun hi ↦ (List.nodup_cons.mp (List.nodup_append.mp h).2.1).1 (by simp [hi])

theorem suffix_position (hn : (A ++ i::B).Nodup) (x : Fin k → ℝ) :
    position (A ++ i::B) x i = spanLen A x :=
  position_at _ _ (fun hi ↦ hn.disjoint hi List.mem_cons_self)

theorem Loop.top_end (L : Loop p i w) (x : Fin k → ℝ) :
    tip p.top x w = ∑ m, x m := by
  obtain ⟨A,ha⟩ := L.top
  exact Shape.tip_last L.valid ha x

theorem Loop.bot_end (L : Loop p i w) (x : Fin k → ℝ) :
    tip p.bottom x i = ∑ m, x m := by
  obtain ⟨B,hb⟩ := L.bottom
  exact Shape.tip_last (p:=Shape.turn p) (Shape.valid_turn L.valid)
    (A:=B++[w]) (by simpa [Shape.turn] using hb) x

theorem Loop.link (L : Loop p i w) (x : Fin k → ℝ) :
    tip p.bottom x w = position p.bottom x i := by
  obtain ⟨B,hb⟩ := L.bottom
  have h := L.valid.2.1
  rw [hb] at h ⊢
  rw [tip,suffix_position h]
  rw [show B ++ [w,i] = (B++[w])++[i] by simp] at h ⊢
  rw [suffix_position h,spanLen_append]
  simp [spanLen]

theorem Loop.jump (L : Loop p i w) (x : Fin k → ℝ) : p.jump x w = -x i := by
  have ht := L.top_end x
  have hb := L.bot_end x
  have hl := L.link x
  unfold tip at ht hb hl
  unfold Rows.jump
  linarith

end Hinge

end Prism
end PMix.Fixed
