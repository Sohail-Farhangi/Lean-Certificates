module
public import IET.TestMotion
public import IET.ExtractionModuloIterate
public import IET.ClockRebase

/-! # Long products under pure lattice substitutions -/

@[expose] public section
noncomputable section
namespace IET.Tests
open MeasureTheory Filter Module Extraction IET.Slide IET.Coefficient
open scoped Matrix
attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {I D K : Type*} [Field K] [AddCommGroup D] [Fintype I] [DecidableEq I]
    {u v u' v' : List I} {w : I → List I}
    (σ : K ≃+* K) (m : Moves u v u' v' w) (φ : Laurent D →+* K) (g : I → D)

open IET.Prefix
variable {u'' v'' : List I} {w' : I → List I} {π : D ≃+ D} {g' : I → D}

theorem transfer_B (h : Pulls φ π σ) (hg : ∀ i, π (g' i) = gain g (w i)) :
    B φ g (fun i => (w' i).flatMap w) = (B φ g' w').map σ * B φ g w := by
  unfold B
  rw [polynomial_transported g g' π.toAddMonoidHom w hg, Matrix.map_mul]
  congr 1
  ext i j
  exact h _

omit [DecidableEq I] in
theorem untwist (M : Matrix I I K) (y : I → K) :
    M *ᵥ (σ.symm ∘ y) = σ.symm ∘ (M.map σ *ᵥ y) := by
  funext i
  simp only [Function.comp_apply,Matrix.mulVec_apply_eq_sum,map_sum,map_mul,Matrix.map_apply,
    RingEquiv.symm_apply_apply]


theorem along_forward (h : Pulls φ π σ) (hg : ∀ i, π (g' i) = gain g (w i))
    (y : I → K) :
    B φ g' w' *ᵥ (σ.symm ∘ (B φ g w *ᵥ y)) =
      σ.symm ∘ (B φ g (fun i => (w' i).flatMap w) *ᵥ y) := by
  rw [untwist,transfer_B σ φ g h hg,Matrix.mulVec_mulVec]

theorem along_reverse (h : Pulls φ π σ) (hg : ∀ i, π (g' i) = gain g (w i))
    (m' : Moves u' v' u'' v'' w') (y : I → K) :
    m'.reverse φ g' (σ.symm ∘ m.reverse φ g y) =
      σ.symm ∘ (m.comp m').reverse φ g y := by
  have hneg : ∀ i, π ((-g') i) = gain (-g) (w i) := by
    intro i
    rw [Pi.neg_apply,map_neg,hg]
    exact (congrFun (next_neg g w) i).symm
  have hb := transfer_B (w' := w') σ φ (-g) h hneg
  apply Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_transpose _).mpr (m'.B_unit φ (-g')))
  rw [m'.reverse_matrix,untwist]
  congr 1
  apply Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_transpose _).mpr (m.B_unit φ (-g)))
  rw [m.reverse_matrix,Matrix.mulVec_mulVec,show (B φ (-g') w')ᵀ.map σ = ((B φ (-g') w').map σ)ᵀ from rfl,
    ← Matrix.transpose_mul,← hb,(m.comp m').reverse_matrix]

end IET.Tests
end
