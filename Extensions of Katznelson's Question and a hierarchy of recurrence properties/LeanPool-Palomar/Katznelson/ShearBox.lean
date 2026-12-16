module
public import Katznelson.ShearTorus

@[expose] public section
noncomputable section
namespace Katznelson.Steps.Skew
open Function Set Filter Topology

def smallBox (k : ℕ) : Set (Torus k) :=
  {x | ∀ j, ‖x j‖ < ((1:ℝ)/4)/2^k}

theorem no_multiple (s : ℕ) (α : ℝ) :
    IsOpen (smallBox (s+1)) ∧ (0:Torus (s+1)) ∈ smallBox (s+1) ∧
    ∀ n ∈ band (s+1) α, ¬∃ x, ∀ i ≤ s+1,
      (skewShift (s+1) α)^[i*n] x ∈ smallBox (s+1) := by
  refine ⟨?_,?_,?_⟩
  · rw [show smallBox (s+1) = ⋂ j : Fin (s+1), {x : Torus (s+1) |
        ‖x j‖ < ((1:ℝ)/4)/2^(s+1)} by ext; simp only [smallBox,mem_ofPred_eq,mem_iInter]]
    exact isOpen_iInter_of_finite fun j => isOpen_lt (continuous_apply j).norm continuous_const
  · intro j
    rw [Pi.zero_apply,norm_zero]
    positivity
  rintro n hn ⟨x,hx⟩
  obtain ⟨a,rfl⟩ := lift_torus x
  apply no_box s α hn a
  intro i hi
  have h₁ := hx i hi
  rw [skew_many] at h₁
  exact h₁ (Fin.last s)

end Katznelson.Steps.Skew
end
