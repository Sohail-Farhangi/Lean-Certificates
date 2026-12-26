module

public import IET.ClockTensor

/-!
# The quotient across different scalar fields

The target is not defined by stipulating that its density is a transform of
the source. A covariance equation for the actual target matrix, after a
faithful change of scalars, suffices to carry its entire visible subspace.
-/

@[expose] public section
noncomputable section

namespace IET.Slide

open IET.Coefficient IET.QuotientLine
open scoped Matrix

variable {ι Δ F K R S : Type*} [AddCommGroup Δ] [Field F] [Field K] [Fintype ι]
  [DecidableEq ι] [CommRing R] [CommRing S] [Algebra F R] [Algebra K S]
  (σ : K ≃+* F) (ρ : S →+* R)
  (hσ : ∀ b, ρ (algebraMap K S b) = algebraMap F R (σ b))

omit [DecidableEq ι] in
theorem eval_pull (C M : Matrix ι ι K) :
    evalFrame (C.map σ) (M.map σ) = σ (evalFrame C M) := by
  change (C.map σ * M.map σ).trace = σ (C * M).trace
  simp [Matrix.trace,Matrix.mul_apply]

include hσ in
theorem test_pull (J : Matrix ι ι S) (M : Matrix ι ι K) :
    test F (J.map ρ) (M.map σ) = ρ (test K J M) := by
  change (extend F R ι (M.map σ) * J.map ρ).trace = ρ (extend K S ι M * J).trace
  have he : extend F R ι (M.map σ) = (extend K S ι M).map ρ := by
    ext i j
    exact (hσ _).symm
  rw [he,← Matrix.map_mul]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.map_apply,map_sum]

include hσ in
theorem visible_pull (hi : Function.Injective ρ) (J : Matrix ι ι S) (M : Matrix ι ι K) :
    M.map σ ∈ visible F (J.map ρ) ↔ M ∈ visible K J := by
  rw [visible,mem_dualV,visible,mem_dualV]
  constructor
  · intro h P hP
    have he := h (P.map σ) (by rw [test_pull σ ρ hσ,hP,map_zero])
    change evalFrame (P.map σ) (M.map σ) = 0 at he
    rw [eval_pull,map_eq_zero_iff _ σ.injective] at he
    exact he
  · intro h P hP
    let Q := P.map σ.symm
    have he : Q.map σ = P := by ext i j; simp [Q]
    rw [← he,test_pull σ ρ hσ,map_eq_zero_iff _ hi] at hP
    rw [← he]
    change evalFrame (Q.map σ) (M.map σ) = 0
    rw [eval_pull,map_eq_zero_iff _ σ.injective]
    exact h Q hP

variable {u v u' v' : List ι} {w : ι → List ι} (m : Moves u v u' v' w)
  (φ : Laurent Δ →+* F) (g : ι → Δ)

def Moves.carry (M : Matrix ι ι F) : Matrix ι ι K := (m.tensor φ g M).map σ.symm

theorem Moves.carry_apply (M : Matrix ι ι F) : (m.carry σ φ g M).map σ = m.tensor φ g M := by
  ext i j
  simp [Moves.carry]

theorem Moves.carry_hom (M : Matrix ι ι F) (y : ι → F) :
    (m.carry σ φ g M).map σ *ᵥ m.reverse φ g y = B φ g w *ᵥ (M *ᵥ y) := by
  rw [m.carry_apply,m.tensor_hom]

include hσ in
theorem Moves.carry_visible (hi : Function.Injective ρ) {b : F} (hb : b ≠ 0)
    (J : Matrix ι ι R) (J' : Matrix ι ι S)
    (h : J'.map ρ = b⁻¹ • (extend F R ι (B φ g w) * J * extend F R ι (B φ (-g) w)ᵀ))
    (M : Matrix ι ι F) : m.carry σ φ g M ∈ visible K J' ↔ M ∈ visible F J := by
  rw [← visible_pull σ ρ hσ hi,m.carry_apply]
  exact m.tensor_visible φ g hb J _ h M

include hσ in
theorem Moves.carry_scalar {b : F} (hb : b ≠ 0) (J : Matrix ι ι R) (J' : Matrix ι ι S)
    (h : J'.map ρ = b⁻¹ • (extend F R ι (B φ g w) * J * extend F R ι (B φ (-g) w)ᵀ))
    {C : Matrix ι ι F} {C' : Matrix ι ι K} (hC : test F J C = 1) (hC' : test K J' C' = 1)
    (M : Matrix ι ι F) (hM : M ∈ visible F J) :
    σ (evalFrame C' (m.carry σ φ g M)) = b * evalFrame C M := by
  rw [← eval_pull,m.carry_apply]
  exact m.tensor_scalar φ g hb J _ h hC (by rw [test_pull σ ρ hσ,hC',map_one]) M hM

end IET.Slide

end
