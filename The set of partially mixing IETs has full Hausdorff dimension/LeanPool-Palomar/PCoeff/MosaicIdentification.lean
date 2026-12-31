module

public import PCoeff.MosaicNoVisit

/-! # Identification of every close class with a positive lap count -/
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


variable {D δ : ℝ}

theorem Close.identify (H : Close p x v s D n) (h : Rail p w)
    (hx : ∀ i, 0 < x i) (hp : 0 < period p w x)
    (hn : D < n * period p w x) (ht : 2 * (n * period p w x) ≤ x w)
    (hc : 0 ≤ C) (hz : ∀ j, |height p τ j| ≤ C) (hw : height p τ w = 0)
    (he : Clear p w (height p τ) D δ x)
    (hN : 2 * ((1+D)*C) * D < n * δ) :
    ∃ m : ℕ, 0 < m ∧ height p (laps w m - v) = 0 ∧ s = -(m * period p w x) ∧
      2 * (m * period p w x) ≤ x w := by
  have hD := (abs_nonneg _).trans H.bound
  obtain ⟨u,hu,_⟩ := candidate h hx (H.miss.trans_lt (by linarith only [ht,hn,hD]))
  have hj := H.no_visit h hx hp hn ht hc hz hw he hN hu
  obtain ⟨m,rfl⟩ := (h.only u).2 (by rw [visits_cost h,hj]; simp)
  obtain ⟨hne,hm⟩ := hu
  rw [lap_vector] at hm
  have hs : s = -(m * period p w x) := by
    rw [H.shift,← jump_eq h.ok hm,laps,dotProduct_smul,smul_eq_mul,dot_atom,h.jump,mul_neg]
  refine ⟨m,Nat.pos_of_ne_zero (by intro e; simp [e] at hne),hm,hs,?_⟩
  have hb := (neg_le_abs s).trans H.bound
  linarith only [hs,hb,hn,ht]

end Mosaic

end PMix.Fixed
