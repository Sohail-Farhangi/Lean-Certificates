module

public import NilBohr.AlweissSpectrumDefs

/-! # The spectrum of a one-point system -/

@[expose] public section
noncomputable section
namespace NilBohr.Alweiss

theorem spectrum_base {Z : Type} [TopologicalSpace Z] [Subsingleton Z]
    (R : Z ≃ₜ Z) (z : Z) {s t : Prefix} (hind : IndependentTail s t) :
    SpectrumBound R (torusPoint t.len t.freq) s.len := by
  let F : (Fin s.len → ℝ) →ₗ[ℝ] (Fin t.len → ℝ) :=
    { toFun := fun v i => if hi : i.val < s.len then v ⟨i.val,hi⟩ else 0
      map_add' := by intro x y; ext i; by_cases h : i.val < s.len <;> simp [h]
      map_smul' := by intro r v; ext i; by_cases h : i.val < s.len <;> simp [h] }
  refine ⟨LinearMap.range F, (LinearMap.finrank_range_le F).trans (by simp), ?_⟩
  intro w f he
  have hz : rowValue (torusPoint t.len t.freq) w = 0 := by
    have h := he.2 z
    rw [Subsingleton.elim (R z) z] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  let a : ℕ → ℤ := fun i => if hi : i < t.len then w ⟨i,hi⟩ else 0
  have ha (i : Fin t.len) : a i = w i := by simp [a]
  let q : ℝ →+ UnitAddCircle := QuotientAddGroup.mk' _
  have hzero : q (∑ j ∈ Finset.range t.len, (a j : ℝ) * t.freq j) = 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => (a j : ℝ) * t.freq j)]
    simp only [map_sum, ha, ← zsmul_eq_mul, map_zsmul]
    exact hz
  obtain ⟨l,hl⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp (show
    ((∑ j ∈ Finset.range t.len, (a j : ℝ) * t.freq j : ℝ) : UnitAddCircle) = 0 from hzero)
  have hsub := hind a l (by simpa only [zsmul_eq_mul,mul_one] using hl.symm)
  refine ⟨fun i => (a i : ℝ), ?_⟩
  ext i
  change (if hi : i.val < s.len then ((a (⟨i.val,hi⟩ : Fin s.len) : ℤ) : ℝ) else 0) = (w i : ℝ)
  by_cases hi : i.val < s.len
  · rw [dite_eq_left hi]; exact congrArg Int.cast (ha i)
  · rw [dite_eq_right hi, ← ha, hsub _ (le_of_not_gt hi) i.isLt, Int.cast_zero]

end NilBohr.Alweiss
