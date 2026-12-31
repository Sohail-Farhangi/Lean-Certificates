module

public import PCoeff.RegionColumn

/-! # Transporting the two forced comparison rays -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Traverse
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock Matrix
open scoped Matrix Classical
variable {k n m : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {i j o w : Fin k}
  {x y z f τ : Fin k → ℝ} {A B U : List (Fin k)}
  {a b c d s t u : ℝ} {G F : Set ℝ}

namespace Region
variable {D H B₀ Q : ℝ}


open Prism
variable {g : Fin k → ℝ}

theorem ratio_col (h : Walk p l r) (hp : p.Valid)
    (hs : Simple p) (ht : p.top = A ++ [w] ∨ p.bottom = A ++ [w])
    (hz : ∀ j, 0 < height p z j) (ha : multiple p (product ℝ l *ᵥ g) w)
    (hb : multiple r g i) :
    ∃ c : ℝ, col l i = c • Pi.single w 1 := by
  obtain ⟨a,_,ha⟩ := ha
  obtain ⟨b,hb,hb'⟩ := hb
  have he : height r (g - (b:ℝ) • Pi.single i 1) = 0 := by
    change row r (_ - _) = 0
    rw [map_sub,map_smul]
    exact sub_eq_zero.mpr hb'
  have hy := ker_walk h hp he
  rw [mulVec_sub,mulVec_smul] at hy
  change row p (_ - _) = 0 at hy
  rw [map_sub,map_smul,sub_eq_zero] at hy
  have h₁ : (b:ℝ) • height p (col l i) = (a:ℝ) • height p (Pi.single w 1) := hy.symm.trans ha
  refine ⟨(b:ℝ)⁻¹ * a,Shape.ray hp hs ht hz (fun j ↦ (col_ge l i j).1) ?_⟩
  rw [mul_smul,← h₁,inv_smul_smul₀ (by positivity : (b:ℝ) ≠ 0)]

theorem unbroken (h : Walk p l r) (hp : p.Valid)
    (hs : Simple p) (ht : p.top = A ++ [w] ∨ p.bottom = A ++ [w])
    (hz : ∀ j, 0 < height p z j) (ha : multiple p (product ℝ l *ᵥ g) w)
    (hb : multiple r g i) :
    i = w ∧ ∀ e ∈ l, e.loser ≠ w := by
  obtain ⟨c,hc⟩ := ratio_col h hp hs ht hz ha hb
  have he : i = w := by
    by_contra hn
    have hj := (col_ge l i i).2 rfl
    rw [hc] at hj
    norm_num [hn] at hj
  subst i
  exact ⟨rfl,col_cover h fun j hj ↦ by rw [hc]; simp [hj]⟩

end Region

end Traverse
end PMix.Fixed
