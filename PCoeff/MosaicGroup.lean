module

public import PCoeff.MosaicWinner

/-! # Two distinguished height functionals of a standard order -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Mosaic
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {x y z v τ : Fin k → ℝ} {a b t s d c : ℝ} {i j w : Fin k}
  {A B U V L : List (Fin k)} {m n : ℕ}

variable {G F : Set ℝ}

variable {o : Fin k}


def flag (o i : Fin k) : ℕ := if i = o then 0 else 1

def keyRow (p : Rows (Fin k)) (o w i : Fin k) :=
  fun y : Fin k → ℝ ↦ height p y i - (flag o i:ℝ)*height p y w

theorem rail_of (h : Axis p o w A B) : Rail p w :=
  ⟨h.1,⟨o::A,h.2.2.1⟩,⟨_,h.2.2.2⟩⟩

theorem one_before (hn : (w::A).Nodup) (hi : i ≠ w) :
    position (w::A) (atom w) i = 1 := by
  have hh : position A (atom w) i = position A (fun _ ↦ 0) i :=
    position_congr (fun j hj ↦ by
      have he : j ≠ w := fun e ↦ (List.nodup_cons.mp hn).1 (e ▸ hj)
      simp [atom,he]) _
  have hz : position A (fun _ ↦ (0:ℝ)) i = 0 := by
    simpa [Pi.zero_def] using position_smul A (0:ℝ) (atom w) i
  rw [position,ite_eq_right hi,hh,hz,add_zero]
  simp [atom]

theorem zero_after (hn : (A++[w]).Nodup) (i : Fin k) (hi : i ∈ A++[w]) :
    position (A++[w]) (atom w) i = 0 := by
  have h := head_position (x := atom w) (y := 0) hn
    (fun j hj ↦ by simp [atom,hj]) i hi
  rw [h]
  simpa using position_smul (A++[w]) (0:ℝ) (atom w) i

theorem Rail.hcount (h : Rail p w) (i : Fin k) :
    height p (atom w) i = if i = w then 0 else -1 := by
  obtain ⟨A,ht⟩ := h.top
  obtain ⟨B,hb⟩ := h.bottom
  have ⟨hn,hm,hf⟩ := h.ok
  rw [ht] at hn
  rw [hb] at hm
  have hi := (hf i).1
  rw [ht] at hi
  rw [height_eq,Suspend.up,dn,ht,hb,zero_after hn i hi]
  by_cases he : i = w
  · simp [he,position]
  rw [one_before hm he,ite_eq_right he,zero_add]

end Mosaic

end PMix.Fixed
