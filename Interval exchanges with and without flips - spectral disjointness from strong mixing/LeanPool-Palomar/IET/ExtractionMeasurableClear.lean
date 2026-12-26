module

public import IET.ExtractionMeasurableFraction
public import IET.ExtractionMeasurableQuotient
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Clearing finitely many denominators, retaining coefficient measurability -/

@[expose] public section
noncomputable section
namespace IET.Extraction

open Filter MeasureTheory Module IET.Coefficient

variable {X G K : Type*} [MeasurableSpace X] [AddCommGroup G] [Field K]
  {P Q : X → Laurent G}

open scoped Matrix

variable [Countable G] [Algebra (Laurent G) K] [IsFractionRing (Laurent G) K]

local notation "φ" => algebraMap (Laurent G) K

theorem clear_finite {ι : Type*} [Fintype ι] (f : ι → X → K)
    (hf : ∀ i, (rational X G K).reg (f i)) :
    ∃ (q : X → Laurent G) (A : ι → X → Laurent G),
      PolynomialFamily q ∧ (∀ i, PolynomialFamily (A i)) ∧
      ∀ x, φ (q x) ≠ 0 ∧ ∀ i, φ (A i x) = φ (q x) * f i x := by
  classical
  change ∀ i, FractionFamily G (f i) at hf
  unfold FractionFamily at hf
  choose a b ha hb h using hf
  let s (i : ι) := Finset.univ.erase i
  refine ⟨_,_, PolynomialFamily.prod Finset.univ b hb,
    fun i => (ha i).mul (PolynomialFamily.prod (s i) b hb),fun x => ⟨?_,?_⟩⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => (h i x).1
  · intro i
    rw [← Finset.mul_prod_erase Finset.univ (fun j => b j x) (Finset.mem_univ i),
      map_mul,map_mul,(h i x).2]
    exact mul_right_comm _ _ _

variable {a b : Type*} [Fintype a] [Fintype b] [DecidableEq b]

/-- Matrix form, applicable to ambient maps, row tests and column lifts. -/
theorem clear_matrix (f : X → (b → K) →ₗ[K] (a → K))
    (hf : (rational X G K).Hom f) :
    ∃ (q : X → Laurent G) (P : X → Matrix a b (Laurent G)),
      PolynomialFamily q ∧ (∀ i j, PolynomialFamily (fun x => P x i j)) ∧
      ∀ x, φ (q x) ≠ 0 ∧ ∀ v, (P x).map φ *ᵥ v = φ (q x) • f x v := by
  let F (i : a × b) (x : X) := LinearMap.toMatrix' (f x) i.1 i.2
  have hF (i) : (rational X G K).reg (F i) :=
    hf (Pi.single i.2 1) (LinearMap.proj i.1)
  obtain ⟨q,T,hq,hT,h⟩ := clear_finite F hF
  let P (x : X) := Matrix.of fun i j => T (i,j) x
  refine ⟨q,P,hq,fun i j => hT (i,j),fun x => ⟨(h x).1,fun v => ?_⟩⟩
  have he : (P x).map φ = φ (q x) • LinearMap.toMatrix' (f x) :=
    Matrix.ext (fun i j => (h x).2 (i,j))
  rw [he,Matrix.smul_mulVec,LinearMap.toMatrix'_mulVec]

end IET.Extraction
end
