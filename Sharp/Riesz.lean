module

public import Sharp.Weighted

/-! # The complete separated product formula -/

@[expose] public section

noncomputable section
open Finset MeasureTheory Filter Topology

namespace Sharp

open scoped ComplexConjugate

theorem symmetric_of_real (μ : ProbabilityMeasure Torus) (h : ∀ k, conj (hat μ k) = hat μ k) :
    SymmetricLaw μ.toMeasure := by
  have he : μ.map (fun x => -x) = μ := by
    apply allHat_injective
    funext k
    change (∫ x, charT (-k) x ∂(μ.toMeasure.map (fun x => -x))) = hat μ k
    rw [integral_map (measurable_neg.aemeasurable) (charT_cont _).aestronglyMeasurable]
    simp_rw [charT_neg_arg, charT_neg (-k), integral_conj]
    exact h k
  exact congrArg (fun ν : ProbabilityMeasure Torus => ν.toMeasure) he

variable {L H : ℕ → ℕ} {a : ℕ → ℤ → ℝ}

structure ProductFormula (L H : ℕ → ℕ) (a : ℕ → ℤ → ℝ) (ν : Measure Torus) : Prop where
  unique : ∀ r e f, Spells L H r e → Spells L H r f → e = f
  represented : ∀ e, BoundedDigits L e → ∀ m, Stops e m →
    hat ν (value H m e) = coeffProd a e m
  absent : ∀ k, (¬ ∃ e, Spells L H k e) → hat ν k = 0

theorem ProductFormula.one_digit {ν : Measure Torus} (hf : ProductFormula L H a ν)
    (ha : ∀ i, Factor (L i) (a i)) (j : ℕ) (r : ℤ) (hr : r ∈ band (L j)) :
    hat ν (H j * r) = a j r := by
  let e := Function.update (fun _ => (0:ℤ)) j r
  have hb : BoundedDigits L e := digit_update (by intro i; simp) hr
  have hs : Stops e (j+1) := fun i hi => Function.update_of_ne (by omega : i ≠ j) _ _
  have h := hf.represented e hb _ hs
  have he : value H (j+1) e = H j * r := by
    unfold e
    rw [value_succ,value_update,Function.update_self,mul_comm]
    simp [value]
  rw [he] at h
  refine h.trans ?_
  rw [coeffProd, prod_eq_single_of_mem j (mem_range.mpr (by omega : j < j+1))]
  · simp [e]
  · intro i _ hi; simp [e,hi,(ha i).init]

theorem ProductFormula.real {ν : Measure Torus} (hf : ProductFormula L H a ν)
    (k : ℤ) : conj (hat ν k) = hat ν k := by
  by_cases hk : ∃ e, Spells L H k e
  · obtain ⟨e,he,m,hm,rfl⟩ := hk
    rw [hf.represented e he m hm]
    simp [coeffProd]
  · rw [hf.absent k hk,map_zero]


/-- Lemma 3.2. Weak convergence, symmetry, uniqueness and the coefficients at all frequencies. -/
theorem riesz_product (ha : ∀ i, Factor (L i) (a i)) (h : Separated L H) :
    ∃ ν : ProbabilityMeasure Torus, Tendsto (rieszStage ha h) atTop (𝓝 ν) ∧
      SymmetricLaw ν.toMeasure ∧ ProductFormula L H a ν.toMeasure ∧
      ∀ j r, r ∈ band (L j) → hat ν (H j * r) = a j r := by
  have he (k : ℤ) : ∃ c, ∀ᶠ m in atTop, hat (rieszStage ha h m) k = c := by
    by_cases hk : ∃ e, Spells L H k e
    · obtain ⟨e,hb,m,hs,rfl⟩ := hk
      exact ⟨_,stable_coeff ha h hb hs⟩
    · exact ⟨0,Eventually.of_forall (absent_coeff ha h hk)⟩
  choose F hF using he
  have hlim (k) : Tendsto (fun m => hat (rieszStage ha h m) k) atTop (𝓝 (F k)) :=
    tendsto_const_nhds.congr' ((hF k).mono fun _ h' => h'.symm)
  obtain ⟨ν,hν,hν'⟩ := weak_limit hlim
  have hf : ProductFormula L H a ν.toMeasure := by
    constructor
    · exact fun _ _ _ => h.unique
    · intro e hb m hs
      obtain ⟨n,hn,hn'⟩ := ((hF _).and (stable_coeff ha h hb hs)).exists
      exact (congrFun hν' _).trans (hn.symm.trans hn')
    · intro k hk
      obtain ⟨n,hn⟩ := (hF k).exists
      exact (congrFun hν' k).trans (hn.symm.trans (absent_coeff ha h hk n))
  exact ⟨ν,hν,symmetric_of_real ν hf.real,hf,hf.one_digit ha⟩

end Sharp
