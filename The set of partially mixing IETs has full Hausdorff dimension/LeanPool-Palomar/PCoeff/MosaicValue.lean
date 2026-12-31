module

public import PCoeff.MosaicLoss

/-! # Passing to an equal absolute mark in a score -/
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

variable {u : List (Fin k)} {f g : ℝ → ℝ} {C : ℝ}


theorem value_eq (he : height p (y - v) = 0) (x z : Fin k → ℝ) (s : ℝ) :
    value p x z v s = value p x z y s := by
  have hv : height p y = height p v := by
    rwa [← applied,sub_vecMul,applied,applied,sub_eq_zero] at he
  have hf : good p x v s = good p x y s := by
    ext t
    simp only [good,Set.mem_ofPred_eq,Match,← applied,sub_vecMul]
    rw [← applied,← applied] at hv
    simp only [hv]
  rw [value,value,hf]

theorem buffer_value (hl : Buffer p w L l) (h : Axis p o w A B)
    (ht : p.top = L++[w]) (hx : ∀ i, 0 < x i) (hm : 0 < m)
    (hd : d = m * period p w x) (hD : 2*d ≤ x w)
    (hv : height p (laps w m - v) = 0) (z : Fin k → ℝ) :
    height p z ⬝ᵥ x -
      value p (product ℝ l *ᵥ x) (product ℝ l *ᵥ z) (product ℝ l *ᵥ v) (-d) =
        m * penalty p o w x z := by
  have he := ker_walk hl.walk h.1 hv
  rw [mulVec_sub] at he
  rw [value_eq he]
  exact hl.loss h ht hx hm hd hD z

end Mosaic

end PMix.Fixed
