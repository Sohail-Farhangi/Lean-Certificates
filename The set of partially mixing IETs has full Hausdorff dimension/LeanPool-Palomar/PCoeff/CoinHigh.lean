module

public import PCoeff.CoinStrip

/-! # Large second size is a forceable property -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Coin
open PMix.Wedge Matrix Finset Real
open scoped Matrix Classical
variable {ι : Type*} {k : ℕ} {A : ι → Square k} {J J' M N : Square k} {δ ε t : ℝ}


def high (A : ι → Square k) (t : ℝ) := {w : List ι | t < second (multiply A w)}

theorem force [NeZero k] (hJ : Jᵀ = -J) (hu : IsUnit J)
    (hJ' : J'ᵀ = -J') (hu' : IsUnit J') (hd : 0 < δ) (he : 0 < ε)
    (h : ∀ w, Controlled J δ (multiply A w))
    (h' : ∀ w, Controlled J' ε (multiply A w)ᵀ)
    (hp : ∀ t : ℝ, ∃ w, t < second (multiply A w)) (t : ℝ) :
    ∃ v, Forces (high A t) v := by
  obtain ⟨v,hv⟩ := hp (undo J' ε t (undo J δ t t))
  refine ⟨v,?_⟩
  intro x y hx hy
  by_contra hm
  have hx' : second (multiply A x) ≤ t := le_of_not_gt hx
  have hy' : second (multiply A y) ≤ t := le_of_not_gt hy
  have hw : second (multiply A (x ++ (v ++ y))) ≤ t := le_of_not_gt hm
  have hw' := h (x ++ (v ++ y))
  rw [← List.append_assoc,multiply_append] at hw hw'
  have hz := strip hJ hu hd (h (x++v)) (h y) hw' hy' hw
  have ha := h' (x++v)
  rw [multiply_append,transpose_mul] at ha
  rw [← second_flip,multiply_append,transpose_mul] at hz
  rw [← second_flip] at hx' hv
  exact hv.not_ge (strip hJ' hu' he (h' v) (h' x) ha hx' hz)

end Coin

end PMix.Fixed
