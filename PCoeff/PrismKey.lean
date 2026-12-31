module

public import PCoeff.PrismTwist
public import PCoeff.MosaicGroup

/-! # The corrected height labels are the heights after the opening move -/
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


open Mosaic Pairs

def opening (o w : Fin k) : Arrow (Fin k) := ⟨.top,w,o⟩

theorem opens (h : Axis p o w A B) : ∃ q, Step p (opening o w) q := by
  obtain ⟨hp,hn,ht,hb⟩ := h
  have hm := hp.2.1
  rw [hb] at hm
  have hv : w ∉ B := fun g ↦ (List.nodup_cons.mp hm).1 (List.mem_append_left _ g)
  refine ⟨_,hn.symm,o::A,[],B,by simp,hv,?_,rfl⟩
  cases p
  exact congrArg₂ Rows.mk ht hb

theorem key (h : Step p (opening o w) q) (hp : p.Valid) (z : Fin k → ℝ) (i : Fin k) :
    height q z i = keyRow p o w i ((opening o w).matrix ℝ *ᵥ z) +
      height p ((opening o w).matrix ℝ *ᵥ z) w := by
  rw [height_step (signed h hp _),apply_row]
  by_cases he : i = o <;> simp [move,opening,keyRow,flag,he]

theorem injective_key (hs : Solitary p) (h : Axis p o w A B) :
    Function.Injective (keyRow p o w) := by
  obtain ⟨q,hq⟩ := opens h
  intro i j he
  apply hs q ((reach_self p).step hq)
  intro y
  rw [key hq h.1,key hq h.1,he]

end Prism
end PMix.Fixed
