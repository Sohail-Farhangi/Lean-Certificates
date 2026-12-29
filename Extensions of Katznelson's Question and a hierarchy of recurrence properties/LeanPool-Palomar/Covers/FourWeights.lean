module
public import Covers.BoundaryWeight
public import Covers.Ramp

/-! Pair the four copies by parity. Unmatched copies have small weight at both ends. -/
@[expose] public section
noncomputable section
namespace Katznelson.FourCopies

variable {x y z w ε : ℝ} {k l i j u v : ℤ}

theorem product_bound (hy : 0 ≤ y ∧ y ≤ 1)
    (hz : 0 ≤ z ∧ z ≤ 1)
    (h : |x-y| ≤ ε) (g : |z-w| ≤ ε) :
    |x*z-y*w| ≤ 2*ε := by
  rw [show x*z-y*w = (x-y)*z + y*(z-w) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hz.1,abs_of_nonneg hy.1,two_mul]
  exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hz.2).trans h)
    ((mul_le_of_le_one_left (abs_nonneg _) hy.2).trans g)

theorem combine (a : Bridge ε x y k) (b : Bridge ε z w l)
    (hi : Corner i) (hj : Corner j) (hu : Corner u) (hv : Corner v)
    (h₁ : (i - (k+j)) % 2 = 0) (h₂ : (u - (l+v)) % 2 = 0) :
    |mass x i * mass z u - mass y j * mass w v| ≤ 2*ε ∧
      ((i = k+j ∧ u = l+v) ∨ mass x i*mass z u ≤ ε ∧ mass y j*mass w v ≤ ε) := by
  obtain ⟨h,h'⟩ := a.corners hi hj h₁
  obtain ⟨g,g'⟩ := b.corners hu hv h₂
  have hx := mass_bounds a.old i
  have hy := mass_bounds a.new j
  have hz := mass_bounds b.old u
  have hw := mass_bounds b.new v
  refine ⟨product_bound hy hz h g,?_⟩
  rcases h' with hi'|h'
  · rcases g' with hu'|g'
    · exact Or.inl ⟨hi',hu'⟩
    exact Or.inr ⟨(mul_le_of_le_one_left hz.1 hx.2).trans g'.1,
      (mul_le_of_le_one_left hw.1 hy.2).trans g'.2⟩
  exact Or.inr ⟨(mul_le_of_le_one_right hx.1 hz.2).trans h'.1,
    (mul_le_of_le_one_right hy.1 hw.2).trans h'.2⟩

end Katznelson.FourCopies
end
