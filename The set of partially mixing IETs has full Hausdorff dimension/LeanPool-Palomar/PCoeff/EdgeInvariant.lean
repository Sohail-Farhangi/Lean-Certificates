module

public import PCoeff.EdgePull

/-! # Invariance of separation on the absolute quotient -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Edge
open PMix.Rauzy Suspend PMix.Fixed.Clock Matrix Finset
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {x y z τ : Fin k → ℝ} {a b t : ℝ} {i j : Fin k} {G : Set ℝ}

variable {u w : List (Fin k)} {v : Fin k → ℝ}


theorem pull_path (h : Walk p l q) (u w : List (Fin k)) :
    ∃ a b : List (Fin k),
      product ℝ l *ᵥ (vector a-vector b) = vector u-vector w := by
  induction h generalizing u w with
  | nil => exact ⟨u,w,by simp [product]⟩
  | @cons p q r e l he hl ih =>
    obtain ⟨a,b,ha⟩ := pull_visit he u w
    obtain ⟨j,i,hj⟩ := ih a b
    refine ⟨j,i,?_⟩
    simp only [product,List.map_cons,List.prod_cons] at hj ⊢
    rw [← mulVec_mulVec,hj,ha]

theorem separated_iff (h : Walk p l q) (hp : p.Valid) :
    Separated p z ↔ Separated q (z ᵥ* product ℝ l) := by
  constructor
  · intro hs a b he
    have ht := hs (unfoldPath l a) (unfoldPath l b) (by
      simpa only [cost,unfold_vector,dotProduct_mulVec] using he)
    unfold same at ht ⊢
    rw [unfold_vector,unfold_vector,← mulVec_sub] at ht
    rw [height_walk h hp,ht,zero_vecMul]
  intro hs a b he
  obtain ⟨i,j,hj⟩ := pull_path h a b
  have hh : cost (z ᵥ* product ℝ l) i = cost (z ᵥ* product ℝ l) j := by
    apply sub_eq_zero.mp
    rw [cost,cost,← dotProduct_sub,← dotProduct_mulVec,hj,dotProduct_sub]
    exact sub_eq_zero.mpr he
  unfold same
  rw [← hj]
  exact ker_walk h hp (hs i j hh)

end Edge

end PMix.Fixed
