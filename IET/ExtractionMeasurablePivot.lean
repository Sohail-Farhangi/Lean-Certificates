module

public import IET.ExtractionMeasurable

/-! # Gaussian elimination by rank-one updates

At a pivot step we use a functional taking value one on the current
residual, unless that residual vanishes. Previously solved columns have
residual zero, so they stay solved. Neither a fixed rank nor nonvanishing
of any prescribed minor is required.
-/

@[expose] public section
noncomputable section
namespace IET.Extraction

open Filter MeasureTheory Module

variable {X K A B C : Type*} [MeasurableSpace X] [Field K] [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] [AddCommGroup C] [Module K C]

namespace Regular

variable {J : Regular X K} {u v : X → K} {a b : X → A}
  {f g : X → A →ₗ[K] B} {l : X → B →ₗ[K] C}

variable [FiniteDimensional K A] [FiniteDimensional K B]

/-- A rational linear functional normalized on a variable vector wherever
that vector is nonzero. No divisibility problem occurs at a zero pivot. -/
theorem Vec.pivot (ha : J.Vec a) :
    ∃ L : X → A →ₗ[K] K, J.Hom L ∧ ∀ x, a x ≠ 0 → L x (a x) = 1 := by
  classical
  let e := finBasis K A
  have aux (s : Finset (Fin (finrank K A))) :
      ∃ L : X → A →ₗ[K] K, J.Hom L ∧
      ∀ x, (∃ i ∈ s, e.coord i (a x) ≠ 0) → L x (a x) = 1 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨_, J.fixed 0, by simp⟩
    | @insert i s _ ih =>
      obtain ⟨L,hL,h₁⟩ := ih
      let t := fun x => (1 - L x (a x)) * (e.coord i (a x))⁻¹
      have ht : J.reg t := J.mul (J.sub (J.const 1) (hL.apply ha).scalar) (J.inv (ha (e.coord i)))
      refine ⟨fun x => L x + t x • e.coord i, hL.add (of_vec ((J.constant _).smul ht)), ?_⟩
      intro x hx
      simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,t]
      by_cases h : e.coord i (a x) = 0
      · rw [h,mul_zero,add_zero]
        apply h₁
        obtain ⟨j,hj,hne⟩ := hx
        exact ⟨j, (Finset.mem_insert.mp hj).resolve_left (by rintro rfl; exact hne h), hne⟩
      · rw [mul_assoc,inv_mul_cancel₀ h,mul_one,add_sub_cancel]
  obtain ⟨L,hL,h₁⟩ := aux Finset.univ
  refine ⟨L,hL,fun x h => h₁ x ?_⟩
  by_contra! hm
  apply h
  rw [← e.sum_repr (a x)]
  exact Finset.sum_eq_zero fun i hi => by
    rw [← Basis.coord_apply, hm i hi,zero_smul]

/-- A measurable generalized inverse on the image. -/
theorem Hom.solve (hf : J.Hom f) :
    ∃ g : X → B →ₗ[K] A, J.Hom g ∧ ∀ x v, f x (g x (f x v)) = f x v := by
  classical
  let e := finBasis K A
  have aux (s : Finset (Fin (finrank K A))) :
      ∃ g : X → B →ₗ[K] A, J.Hom g ∧
        ∀ x i, i ∈ s → f x (g x (f x (e i))) = f x (e i) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨_,J.fixed 0,by simp⟩
    | @insert i s _ ih =>
      obtain ⟨g,hg,hi⟩ := ih
      let r (x : X) := e i - g x (f x (e i))
      have hr : J.Vec r := (J.constant _).sub (hg.apply (hf (e i)))
      obtain ⟨L,hL,h₁⟩ := (hf.apply hr).pivot
      let d (x : X) := LinearMap.id - (f x).comp (g x)
      have hd : J.Hom d := (J.fixed LinearMap.id).sub (hf.comp hg)
      refine ⟨fun x => g x + ((L x).comp (d x)).smulRight (r x),
        hg.add (fun w => hr.smul (hL.apply (hd w)).scalar), ?_⟩
      intro x j hj
      simp only [LinearMap.add_apply,LinearMap.smulRight_apply,LinearMap.comp_apply,
        map_add,map_smul,d,LinearMap.sub_apply,LinearMap.id_apply]
      rcases Finset.mem_insert.mp hj with rfl|hj
      · have he : f x (r x) = f x (e j) - f x (g x (f x (e j))) := map_sub _ _ _
        by_cases h : f x (r x) = 0
        · rw [h,smul_zero,add_zero]
          exact (sub_eq_zero.mp (he.symm.trans h)).symm
        · rw [← he,h₁ x h,one_smul,he,add_sub_cancel]
      · rw [hi x j hj,sub_self,map_zero,zero_smul,add_zero]
  obtain ⟨g,hg,hi⟩ := aux Finset.univ
  refine ⟨g,hg,fun x v => ?_⟩
  rw [← e.sum_repr v]
  simp only [map_sum,map_smul,hi x _ (Finset.mem_univ _)]

end Regular
end IET.Extraction
end
