module

public import PCoeff.EdgeLinearWord

/-! # Integer relations must hold identically for every choice of signed heights -/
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


theorem Separated.relations (hs : Separated p (height p z)) (hp : p.Valid)
    {n : ℕ} (v : Fin n → Fin k) (m : Fin n → ℤ)
    (h : ∑ i, (m i:ℝ) * height p z (v i) = 0) (x : Fin k → ℝ) :
    ∑ i, (m i:ℝ) * height p x (v i) = 0 := by
  obtain ⟨a,b,h₁⟩ := linear_word v m
  have he := hs a b (sub_eq_zero.mp ((h₁ _).trans h))
  rw [← h₁]
  exact sub_eq_zero.mpr (roof_eq hp he x)

theorem Separated.zero_of_eq (hs : Separated p (height p z)) (hp : p.Valid)
    {n : ℕ} (v : Fin n → Fin k) (m w : Fin n → ℤ)
    (h : ∑ i, m i • height p z (v i) = ∑ i, w i • height p z (v i))
    (x : Fin k → ℝ) :
    ∑ i, ((m i:ℝ) - (w i:ℝ)) * height p x (v i) = 0 := by
  have hh : ∑ i, ((m-w) i:ℝ) * height p z (v i) = 0 := by
    simpa only [Pi.sub_apply,Int.cast_sub,sub_mul,Finset.sum_sub_distrib,zsmul_eq_mul] using
      sub_eq_zero.mpr h
  simpa only [Pi.sub_apply,Int.cast_sub] using hs.relations hp v (m-w) hh x

end Edge

end PMix.Fixed
