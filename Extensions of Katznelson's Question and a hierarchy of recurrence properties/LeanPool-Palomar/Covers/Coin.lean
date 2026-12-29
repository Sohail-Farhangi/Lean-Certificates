module
public import Covers.Events

/-! The fair signed update and the domination needed at zero masses. -/
@[expose] public section
noncomputable section
namespace Katznelson.Belief
open Set Filter Topology Function TopologicalSpace Routing

namespace Law
variable {S : Set Profile}

theorem certify {x : Weight} (h0 : ∀ C, 0 ≤ x C) (h1 : x ⊤ = 1)
    (hs : ∀ C : Event, Disjoint (C:Set Profile) S → x C = 0)
    (hd : ∀ C D, x C = x (C ⊓ D) + x (C ⊓ Dᶜ)) : Legal S x := by
  refine ⟨fun C => ⟨h0 C,?_⟩,h1,hs,hd⟩
  have h := hd ⊤ C
  rw [top_inf_eq,top_inf_eq,h1] at h
  linarith [h0 Cᶜ]

def cov (μ : Law S) (C D : Event) := μ.mass (C ⊓ D) - μ.mass C * μ.mass D
def value (μ : Law S) (D : Event) (s : ℝ) (C : Event) := μ.mass C + s * μ.cov C D

theorem cov_sq (μ : Law S) (D : Event) :
    μ.cov D D = μ.mass D * (1-μ.mass D) := by rw [cov,inf_idem]; ring

theorem cov_bounds (μ : Law S) (C D : Event) :
    |μ.cov C D| ≤ μ.mass C := by
  have h := μ.bound C
  have d := μ.bound D
  have hh := μ.le_left C D
  have hp := (μ.bound (C ⊓ D)).1
  unfold cov
  exact abs_le.mpr ⟨by nlinarith [h.1,d.2], by nlinarith [h.1,d.1]⟩

theorem tilt_bounds (μ : Law S) (D : Event) {s : ℝ} (hs : |s| ≤ 1) (C : Event) :
    0 ≤ μ.value D s C ∧ μ.value D s C ≤ 2 * μ.mass C := by
  have h : |s * μ.cov C D| ≤ μ.mass C := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs).trans (μ.cov_bounds C D)
  unfold value
  obtain ⟨ha,hb⟩ := abs_le.mp h
  constructor <;> linarith

end Law

end Katznelson.Belief
end
