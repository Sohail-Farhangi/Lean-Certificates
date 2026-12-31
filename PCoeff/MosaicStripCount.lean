module

public import PCoeff.MosaicRecognition

/-! # There is exactly one visit outside the long interval -/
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


theorem Rail.cost_laps (h : Rail p w) (b : ℕ) :
    cost (height p (atom w)) (List.replicate b w) = 0 := by
  rw [cost,lap_vector,laps,dotProduct_smul,dot_atom,h.hcount,ite_eq_left rfl,smul_zero]

theorem Rail.strip (h : Rail p w) (hx : ∀ i, 0 < x i) {b : ℕ}
    (hf : follows p x (List.replicate b w ++ [j]) a t) (hj : j ≠ w)
    {u : List (Fin k)} (hu : follows p x u a c)
    (hc : cost (height p (atom w)) u = -1) :
    ∃ q, u = List.replicate b w ++ [j] ++ List.replicate q w := by
  have hr : cost (height p (atom w)) (List.replicate b w ++ [j]) = -1 := by
    rw [cost_add,h.cost_laps,zero_add,cost_one,h.hcount,ite_eq_right hj]
  by_cases he : (List.replicate b w ++ [j]).length ≤ u.length
  · obtain ⟨l,rfl,_⟩ := follow_prefix h.ok hx hf hu he
    rw [cost_add,hr] at hc
    obtain ⟨q,hq⟩ := (h.only l).2 (by linarith only [hc])
    exact ⟨q,by rw [hq]⟩
  obtain ⟨z,hz,_,_⟩ := take_last hf
  have hlen : u.length ≤ (List.replicate b w).length := by
    simp only [List.length_append,List.length_singleton] at he
    omega
  obtain ⟨l,hl,_⟩ := follow_prefix h.ok hx hu hz hlen
  have hv := h.cost_laps b
  rw [hl,cost_add,hc] at hv
  linarith only [hv,(h.only l).1]

end Mosaic

end PMix.Fixed
