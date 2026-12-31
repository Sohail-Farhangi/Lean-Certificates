module

public import PMix.AffineWitness
public import PCoeff.Skew

/-! # Detecting affine expansion on any two test directions -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Absolute
open PMix.Fixed.Suspend PMix.Rauzy PMix.Window Matrix Finset
open scoped Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {e f : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {x y z : Fin k → ℝ} {t : ℝ} {i j : Fin k}

open PMix.Wedge
variable {J : Square k} {u : Row k} {U : Submodule ℝ (Blade k)}

variable {ι η : Type*} {A : ι → Square k} {M N : Square k}

theorem affine_pair (h : Separating A) (ha : ∀ i, IsUnit (A i))
    [Finite η] {P : η → Square k} (hp : ∀ i, IsUnit (P i))
    {i j : Row k} (hc : cross (N *ᵥ i) (N *ᵥ j) ≠ 0)
    (hr : ∀ m : ℕ, ∃ (r : η), ∃ w, multiply A w = (M + (m:ℝ) • N) * P r) :
    Boosts A := by
  rintro ⟨x,y⟩ hz
  obtain ⟨v,hv⟩ := h.hit ha hc (pairs_ne hz)
  let D := multiply A v
  have hne : push (D * N) (cross x y) ≠ 0 := by
    rw [push_mul,push_cross,push_cross]
    intro he
    apply hv
    change test (N *ᵥ i) (N *ᵥ j) (cross (x ᵥ* D) (y ᵥ* D)) = 0
    rw [← test_push,push_cross,he,map_zero]
  have hall : ∀ᶠ m : ℕ in atTop, ∀ r, (x,y) ∈ boosts
      ((D * M) * P r + (m:ℝ) • ((D * N) * P r)) := by
    apply eventually_all.mpr
    intro r
    apply affine_large
    rw [← push_cross,push_mul]
    intro he
    apply hne
    rw [← push_inverse (hp r) (push (D * N) (cross x y)),he,map_zero]
  obtain ⟨m,hm⟩ := hall.exists
  obtain ⟨r,w,hw⟩ := hr m
  refine ⟨v ++ w,?_⟩
  rw [multiply_append,hw,← Matrix.mul_assoc,Matrix.mul_add,Matrix.mul_smul,Matrix.add_mul,
    Matrix.smul_mul]
  exact hm r


end Absolute

end PMix.Fixed
