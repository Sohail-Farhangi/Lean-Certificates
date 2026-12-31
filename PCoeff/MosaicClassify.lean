module

public import PCoeff.MosaicGroup
public import PCoeff.MosaicStride
public import PCoeff.EdgeCost

/-! # The absolute class test for a single small label -/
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


theorem hflag (h : Axis p o w A B) (i : Fin k) :
    height p (atom o) i = (flag o i:ℝ) := by
  have ⟨hn,hm,hf⟩ := h.1
  have hi := (hf i).2
  have hb : p.bottom = (w::B)++[o] := h.2.2.2
  rw [hb] at hi hm
  rw [h.2.2.1] at hn
  rw [height_eq,Suspend.up,dn,h.2.2.1,hb,zero_after hm i hi]
  by_cases he : i = o
  · simp [he,position,flag]
  rw [one_before hn he]
  simp [flag,he]

theorem classify (h : Axis p o w A B) {b q m : ℕ}
    (he : height p ((laps w b + atom j + laps w q) - (laps w m + atom i)) = 0) :
    keyRow p o w j = keyRow p o w i := by
  have hh (y) := roof_eq h.1 he y
  simp only [laps,dotProduct_add,dotProduct_smul,smul_eq_mul,dot_atom] at hh
  have h₁ := hh (atom o)
  rw [hflag h,hflag h,hflag h,show flag o w = 1 by simp [flag,h.2.1.symm],
    Nat.cast_one] at h₁
  funext y
  unfold keyRow
  linarith only [hh y,congrArg (fun c ↦ c * height p y w) h₁]

theorem height_zero (hp : p.Valid) (hc : ∀ y, height p y ⬝ᵥ x = 0) :
    height p x = 0 := by
  funext j
  have he := hc (atom j)
  rw [← applied,← Matrix.dotProduct_mulVec,← vecMul_transpose,skew hp,
    vecMul_neg,applied,dotProduct_comm,dot_atom,Pi.neg_apply,neg_eq_zero] at he
  exact he

end Mosaic

end PMix.Fixed
