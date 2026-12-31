module

public import PCoeff.OrderExtremes
public import PCoeff.EdgeRelations

/-! # Rank three in the return-time group of a nonflat standard pair -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Order
open PMix.Rauzy
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {l : List (Arrow (Fin k))} {x : Fin k → ℝ} {u : ℝ} {a b i : Fin k}
  {A B V W : List (Fin k)}

open Matrix Finset
open scoped Matrix
variable {j : Fin k} {v : List (Arrow (Fin k))}

open PMix.Fixed.Edge Suspend


variable (h : Axis p a b A B) {z : Fin k → ℝ}
include h

theorem Axis.three_zero (hi : i ∈ A) (hj : j ∈ A) (he : height p x i ≠ height p x j)
    {c s t : ℝ} (hz : ∀ z, c*height p z a + s*height p z i + t*height p z j = 0) :
    c = 0 ∧ s = 0 ∧ t = 0 := by
  have hh (r u : ℝ) : c*(-u) + s*(r-u) + t*(r-u) = 0 := by
    let y (l : Fin k) := if l = a then r else if l = b then u else 0
    obtain ⟨h₁,h₂⟩ := h.extremes (z:=y) (fun l ha hb ↦ by simp [y,ha,hb])
    simpa only [h₁,h₂ i hi,h₂ j hj,show y a = r by simp [y],
      show y b = u by simp [y,h.2.1.symm]] using hz y
  have hc : c = 0 := by linarith only [hh 1 1]
  have ht : t = -s := by linarith only [hh 1 0]
  have hs : s = 0 := by
    apply (mul_eq_zero.mp (show s * (height p x i - height p x j) = 0 from by
      have he' := hz x
      rw [hc,ht] at he'
      linarith only [he'])).resolve_right
    exact sub_ne_zero.mpr he
  exact ⟨hc,hs,by rw [ht,hs,neg_zero]⟩

end Order

end PMix.Fixed
