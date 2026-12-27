module
public import Revision.XIDiagonal
public import Revision.XISpan

/-! Admissible densities. The weighted normal derivative condition rules out a simple zero-weight collision. -/
@[expose] public section
noncomputable section
namespace Katznelson.Substitutions
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MvPolynomial

variable {I : Type} {i j : I} {f g : R} {w m : I → ℕ} {p q : M I}

def transverse (m : I → ℕ) (i j : I) (p : M I) :=
  (m j : M I) * pderiv i p - (m i : M I) * pderiv j p

structure Regular (g : R) (w m : I → ℕ) (p : M I) : Prop where
  weight : ∀ i, w i ≠ 1
  mass : ∀ i, 0 < m i
  boundary : ∀ i, w i = 0 → atX i g ∣ p
  collision : ∀ i j, i ≠ j → w i = 0 → w j = 0 → wall i j ∣ transverse m i j p

theorem Regular.combine {r : M I} (a : Regular g w m p) (b : Regular g w m q)
    (c : Regular g w m r) (s : ℚ) : Regular g w m (p+s • (q-r)) := by
  refine ⟨a.weight,a.mass,?_,?_⟩
  · intro i h
    rw [Algebra.smul_def]
    exact dvd_add (a.boundary _ h) (dvd_mul_of_dvd_right
      (dvd_sub (b.boundary _ h) (c.boundary _ h)) _)
  intro i j h hi hj
  have he : transverse m i j (p+s • (q-r)) = transverse m i j p +
      s • (transverse m i j q-transverse m i j r) := by
    have hs (l : I) : pderiv l (s • (q-r)) = s • (pderiv l q - pderiv l r) := by
      change (pderiv l).toLinearMap (s • (q-r)) = _
      rw [map_smul,map_sub]
      rfl
    simp only [transverse,map_add,hs]
    simp only [Algebra.smul_def]
    ring
  rw [he,Algebra.smul_def]
  exact dvd_add (a.collision _ _ h hi hj) (dvd_mul_of_dvd_right
    (dvd_sub (b.collision _ _ h hi hj) (c.collision _ _ h hi hj)) _)


end Katznelson.Substitutions
end
