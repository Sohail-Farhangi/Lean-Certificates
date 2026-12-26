module
public import IET.EndpointKernel
public import IET.CoefficientMenu

/-! # A Laurent matrix for the kernel action in redundant coordinates -/

@[expose] public section
namespace IET.Endpoint

open IET.Coefficient Matrix

variable {ι F Γ : Type*} [Field F] [AddCommGroup Γ] [Fintype ι]

theorem Rows.matrix {M : Subgroup Fˣ} {P : Data ι F → Prop} {T : Data ι F → Data ι F}
    (h : Rows M P T)
    (φ : Laurent Γ →+* F) (hM : ∀ c ∈ M, ∃ v, φ (AddMonoidAlgebra.single v 1) = (c : F)) :
    ∃ A : Matrix (ι × Bool) (ι × Bool) (Laurent Γ),
      (∀ i j v, (A i j).coeff v ∈ ({0, 1} : Set ℂ)) ∧
      ∀ d, P d → (A.map φ) *ᵥ topValue d = topValue (T d) := by
  classical
  choose j c hc he using h
  choose v hv using fun i => hM (c i) (hc i)
  let A : Matrix (ι × Bool) (ι × Bool) (Laurent Γ) :=
    Matrix.of fun i k => if k = j i then AddMonoidAlgebra.single (v i) 1 else 0
  refine ⟨A, ?_, ?_⟩
  · intro i k x
    by_cases hk : k = j i
    · by_cases hx : v i = x <;> simp [A, hk, hx]
    · simp [A, hk]
  · intro d hd
    funext i
    rw [he i d hd, Matrix.mulVec_apply, dotProduct]
    simp [A, Matrix.map_apply, apply_ite φ, ite_mul, hv]

end IET.Endpoint
