module

public import IET.SplitPoly
public import Mathlib.Algebra.MvPolynomial.Equiv

/-! # Generic frame field and its translation-invariant scalars -/

@[expose] public section
noncomputable section
namespace IET.Split.Frames

open MvPolynomial
variable {ι κ K E : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [Field K] [Field E] [Algebra K E]

structure Generic (ι κ K E : Type*) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [Field K] [Field E] [Algebra K E] where
  a : Matrix ι ι E
  b : Matrix κ κ E
  ha : IsUnit a.det
  hb : IsUnit b.det
  gen : ∃ s : Set E, s.Finite ∧ IntermediateField.adjoin K s = ⊤
  move : ∀ (σ : K ≃+* K) (A : Matrix ι ι K) (B : Matrix κ κ K) (U : Matrix ι ι K)
      (V : Matrix κ κ K), IsUnit A.det → IsUnit B.det → IsUnit U.det → IsUnit V.det →
      ∃ τ : E ≃+* E, (∀ c : K, τ (algebraMap K E c) = algebraMap K E (σ c)) ∧
        a.map τ = A.map (algebraMap K E) * a * U.map (algebraMap K E) ∧
        b.map τ = B.map (algebraMap K E) * b * V.map (algebraMap K E)
  fixed : ∀ x : E, (∀ (τ : E ≃+* E) (A : Matrix ι ι K) (B : Matrix κ κ K),
      IsUnit A.det → IsUnit B.det → (∀ c : K, τ (algebraMap K E c) = algebraMap K E c) →
      a.map τ = A.map (algebraMap K E) * a →
      b.map τ = B.map (algebraMap K E) * b → τ x = x) → x ∈ Set.range (algebraMap K E)

variable [Algebra (Poly ι κ K) E] [IsFractionRing (Poly ι κ K) E]
  [IsScalarTower K (Poly ι κ K) E] [Infinite K]

local notation "δ" => algebraMap (Poly ι κ K) E
local notation "γ" => algebraMap K E

theorem generic_moves (σ : K ≃+* K) (A : Matrix ι ι K) (B : Matrix κ κ K) (U : Matrix ι ι K)
    (V : Matrix κ κ K) (ha : IsUnit A.det) (hb : IsUnit B.det) (hu : IsUnit U.det)
    (hv : IsUnit V.det) :
    ∃ τ : E ≃+* E, (∀ p, τ (δ p) = δ (sub A B U V (MvPolynomial.map σ.toRingHom p))) ∧
      (∀ c : K, τ (γ c) = γ (σ c)) ∧
      ((one ι κ K).map δ).map τ = A.map γ * (one ι κ K).map δ * U.map γ ∧
      ((two ι κ K).map δ).map τ = B.map γ * (two ι κ K).map δ * V.map γ := by
  obtain ⟨e,he⟩ := poly_equiv A B U V ha hb hu hv
  let g := (MvPolynomial.mapEquiv (Index ι κ) σ).trans e
  let τ : E ≃+* E := IsFractionRing.ringEquivOfRingEquiv g
  have ht (p) : τ (δ p) = δ (sub A B U V (MvPolynomial.map σ.toRingHom p)) := by
    change IsFractionRing.ringEquivOfRingEquiv g (δ p) = _
    rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap]
    exact congrArg δ (he _)
  have hδ (c : K) : δ (C c) = γ c := (IsScalarTower.algebraMap_apply K (Poly ι κ K) E c).symm
  have hr (T : Matrix ι ι K) : (T.map (C (σ := Index ι κ))).map δ = T.map γ := by
    ext; exact hδ _
  have hr' (T : Matrix κ κ K) : (T.map (C (σ := Index ι κ))).map δ = T.map γ := by
    ext; exact hδ _
  refine ⟨τ,ht,fun c => ?_,?_,?_⟩
  · rw [← hδ,ht,map_C,subconst,hδ]; rfl
  · have e1 : ((one ι κ K).map δ).map τ = ((one ι κ K).map (sub A B U V)).map δ := by
      ext i j
      simpa only [map_X] using! ht (X (.inl (i,j)))
    rw [e1,subone,Matrix.map_mul,Matrix.map_mul,hr,hr]
  · have e2 : ((two ι κ K).map δ).map τ = ((two ι κ K).map (sub A B U V)).map δ := by
      ext i j
      simpa only [map_X] using! ht (X (.inr (i,j)))
    rw [e2,subtwo,Matrix.map_mul,Matrix.map_mul,hr',hr']


theorem generic_available : Nonempty (Generic ι κ K E) := by
  have hi := IsFractionRing.injective (Poly ι κ K) E
  have hδ (c : K) : δ (C c) = γ c := (IsScalarTower.algebraMap_apply K (Poly ι κ K) E c).symm
  have hdet : δ (prodDet ι κ K) ≠ 0 := (map_ne_zero_iff δ hi).mpr detne
  rw [prodDet,map_mul,RingHom.map_det,RingHom.map_det,RingHom.mapMatrix_apply,
    RingHom.mapMatrix_apply] at hdet
  refine ⟨⟨(one ι κ K).map δ,(two ι κ K).map δ,isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul hdet),
    isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hdet),?_,?_,?_⟩⟩
  · let f : Index ι κ → E := fun j => δ (X j)
    let M := IntermediateField.adjoin K (Set.range f)
    refine ⟨Set.range f,Set.finite_range _,eq_top_iff.mpr ?_⟩
    have hmem (p : Poly ι κ K) : δ p ∈ M := by
      induction p using MvPolynomial.induction_on with
      | C c => rw [hδ]; exact M.algebraMap_mem c
      | add p q hp hq => rw [map_add]; exact M.add_mem hp hq
      | mul_X p j hp =>
        rw [map_mul]
        exact M.mul_mem hp (IntermediateField.subset_adjoin _ _ (Set.mem_range_self j))
    intro x _
    obtain ⟨p,q,_,rfl⟩ := IsFractionRing.div_surjective (Poly ι κ K) x
    exact M.div_mem (hmem p) (hmem q)
  · intro σ A B U V ha hb hu hv
    obtain ⟨τ,-,ht⟩ := generic_moves (E := E) σ A B U V ha hb hu hv
    exact ⟨τ,ht⟩
  · intro x hx
    obtain ⟨p,q,hq,rfl⟩ := IsFractionRing.div_surjective (Poly ι κ K) x
    have hq : q ≠ 0 := nonZeroDivisors.ne_zero hq
    have hq' : δ q ≠ 0 := (map_ne_zero_iff δ hi).mpr hq
    have hp : ∀ (A : Matrix ι ι K) (B : Matrix κ κ K), IsUnit A.det → IsUnit B.det →
        sub A B 1 1 p * q = p * sub A B 1 1 q := by
      intro A B hA hB
      obtain ⟨τ,ht,hc,h1,h2⟩ := generic_moves (E := E) (RingEquiv.refl K) A B 1 1 hA hB
        (by simp) (by simp)
      simp only [Matrix.map_one, map_zero, map_one, Matrix.mul_one] at h1 h2
      have he := hx τ A B hA hB hc h1 h2
      rw [map_div₀,div_eq_div_iff ((map_ne_zero_iff τ τ.injective).mpr hq') hq'] at he
      have ht' (r) : τ (δ r) = δ (sub A B 1 1 r) := by simpa [MvPolynomial.map_id] using ht r
      apply hi
      rw [map_mul,map_mul,← ht',← ht']
      exact he
    obtain ⟨c,hc⟩ := fixed_poly p q hq hp
    exact ⟨c,by rw [hc,map_mul,hδ,mul_div_cancel_right₀ _ hq']⟩

end IET.Split.Frames
end
