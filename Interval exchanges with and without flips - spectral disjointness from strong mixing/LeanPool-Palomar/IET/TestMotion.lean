module
public import IET.TestTrace
public import IET.ExtractionMeasurableVisible

/-! # Transporting the rational trace quotient to a line on Hom -/

@[expose] public section
noncomputable section
namespace IET.Tests
open MeasureTheory Filter Module Extraction IET.Slide IET.Coefficient
open scoped Matrix
attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {I D K : Type*} [Field K] [AddCommGroup D] [Fintype I] [DecidableEq I]
    {u v u' v' : List I} {w : I → List I}
    (σ : K ≃+* K) (m : Moves u v u' v' w) (φ : Laurent D →+* K) (g : I → D)

def twisted (a : (I → K) ≃ₗ[K] (I → K)) :
    (I → K) ≃ₛₗ[(σ.symm : K →+* K)] (I → K) where
  toFun x := σ.symm ∘ (a x)
  invFun y := a.symm (σ ∘ y)
  left_inv x := by simp [Function.comp_def]
  right_inv y := by simp [Function.comp_def]
  map_add' x y := by ext; simp
  map_smul' c x := by ext; simp

def forward : (I → K) ≃ₛₗ[(σ.symm : K →+* K)] (I → K) :=
  twisted σ (column _ (m.B_unit φ g))

def backward : (I → K) ≃ₛₗ[(σ.symm : K →+* K)] (I → K) :=
  twisted σ (m.reverse φ g)

omit [DecidableEq I] in
theorem with_scalars (M : Matrix I I K) (y : I → K) :
    σ ∘ (M *ᵥ y) = M.map σ *ᵥ (σ ∘ y) := by
  funext i
  simp only [Function.comp_apply,Matrix.mulVec_apply_eq_sum,map_sum,map_mul,Matrix.map_apply]

theorem move_carry (P : Matrix I I K) :
    move (forward σ m φ g) (backward σ m φ g) (Matrix.toLin' P) =
      Matrix.toLin' (m.carry σ φ g P) := by
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := (backward σ m φ g).surjective x
  refine (move_apply (σ := σ.symm) (forward σ m φ g) (backward σ m φ g) (Matrix.toLin' P) y).trans ?_
  rw [Matrix.toLin'_apply,Matrix.toLin'_apply]
  change σ.symm ∘ (B φ g w *ᵥ (P *ᵥ y)) = _ *ᵥ (σ.symm ∘ (m.reverse φ g y))
  rw [← m.carry_hom σ φ g P y,with_scalars]
  congr 1
  ext
  simp

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) (S : X → X)
  (s : X → K ≃+* K) (α β : Motion s (I → K)) (c : X → K)
  {R : Regular X K} {U : X → Submodule K (Matrix I I K)} {C : X → Matrix I I K}

theorem line (hu : R.Good U) (hc : R.Vec C)
    (hn : ∀ᵐ x ∂μ, ∃ P ∈ U x, evalFrame (C x) P = 1)
    (h0 : ∀ᵐ x ∂μ, c x ≠ 0)
    (ht : ∀ᵐ x ∂μ, ∀ P, ∃ Q,
      motion α β x (Matrix.toLin' P) = Matrix.toLin' Q ∧
      (Q ∈ U (S x) ↔ P ∈ U x) ∧
      (P ∈ U x → evalFrame (C (S x)) Q = c x * s x (evalFrame (C x) P))) :
    ∃ H ℓ, Line μ S R (motion α β) H ℓ c := by
  let E := Matrix.toLin' (R := K) (m := I) (n := I)
  let H (x) := (U x).map E.toLinearMap
  let ℓ (x) := (evalFrame (C x)).comp E.symm.toLinearMap
  have hH : R.Good H := hu.map (R.fixed E.toLinearMap)
  have hmem (x) (P) : E P ∈ H x ↔ P ∈ U x :=
    ⟨by rintro ⟨Q,hQ,e⟩; exact E.injective e ▸ hQ, fun h => ⟨P,h,rfl⟩⟩
  have hval (x) (P) : ℓ x (E P) = evalFrame (C x) P := by
    change evalFrame (C x) (E.symm (E P)) = _
    rw [E.symm_apply_apply]
  refine ⟨H,ℓ,⟨hH,?_⟩,?_,?_,h0,?_⟩
  · filter_upwards [ht] with x hx
    ext y
    obtain ⟨f,rfl⟩ := (motion α β x).surjective y
    obtain ⟨P,rfl⟩ := E.surjective f
    obtain ⟨Q,hq,he,_⟩ := hx P
    change motion α β x (E P) ∈ motion α β x '' (H x : Set _) ↔ motion α β x (E P) ∈ H (S x)
    rw [Extraction.mem_image (motion α β x).injective,SetLike.mem_coe,hmem]
    change motion α β x (E P) = E Q at hq
    rw [hq,hmem,he]
  · intro y
    exact Regular.of_scalar (hc (IET.QuotientLine.tracePair K I (E.symm y)))
  · filter_upwards [hn] with x hx
    obtain ⟨P,hp,he⟩ := hx
    exact ⟨E P,(hmem x P).mpr hp,by rw [hval,he]; exact one_ne_zero⟩
  · filter_upwards [ht] with x hx y hy
    obtain ⟨P,rfl⟩ := E.surjective y
    obtain ⟨Q,hq,_,he⟩ := hx P
    change motion α β x (E P) = E Q at hq
    rw [hq,hval,hval]
    exact he ((hmem x P).mp hy)

end IET.Tests
end
