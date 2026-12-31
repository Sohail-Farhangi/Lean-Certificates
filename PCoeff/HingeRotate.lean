module

public import PCoeff.HingeFan

/-! # Rotations of the losing tail and concatenation of reaches -/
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

variable {a b c d e : Fin k} {C D E F : List (Fin k)}


theorem chain (h : Reach r p) (g : Reach p q) : Reach r q := by
  obtain ⟨_,h⟩ := h
  obtain ⟨_,g⟩ := g
  exact ⟨_,h.append g⟩

theorem rotate (s : Side) (w : Fin k) (A B C D : List (Fin k))
    (hn : (B ++ w :: (C ++ D)).Nodup) :
    Reach (orient s (A ++ [w]) (B ++ w :: (C ++ D)))
      (orient s (A ++ [w]) (B ++ w :: (D ++ C))) := by
  have hb : w ∉ B := fun h ↦ hn.disjoint h List.mem_cons_self
  have hc := (List.nodup_cons.mp (List.nodup_append.mp hn).2.1).1
  rw [List.mem_append,not_or] at hc
  have hw := walk_run s w A B C D.reverse hb hc.1 (by simpa using hc.2)
  rw [List.reverse_reverse] at hw
  exact ⟨_,hw⟩

theorem turnT (hv : p.Valid) (ht : p.top = A ++ [w]) (hb : p.bottom = B ++ w :: (C ++ D)) :
    Reach p ⟨A ++ [w], B ++ w :: (D ++ C)⟩ := by
  have hm := hv.2.1
  rw [hb] at hm
  have he : p = orient .top (A ++ [w]) (B ++ w :: (C ++ D)) := by
    cases p; exact congrArg₂ Rows.mk ht hb
  rw [he]
  exact rotate .top w A B C D hm

theorem turnB (hv : p.Valid) (ht : p.top = B ++ w :: (C ++ D)) (hb : p.bottom = A ++ [w]) :
    Reach p ⟨B ++ w :: (D ++ C), A ++ [w]⟩ := by
  have hm := hv.1
  rw [ht] at hm
  have he : p = orient .bottom (A ++ [w]) (B ++ w :: (C ++ D)) := by
    cases p; exact congrArg₂ Rows.mk ht hb
  rw [he]
  exact rotate .bottom w A B C D hm

end Hinge

end Prism
end PMix.Fixed
