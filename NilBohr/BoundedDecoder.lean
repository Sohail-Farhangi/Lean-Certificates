module

public import NilBohr.ReverseModels
public import NilBohr.AlweissCompact

/-!
# A bounded decoder controlling all proper tails

Encode every iterated suffix together with the original expression. Because
each exponent is positive, the first `D + 1` suffixes suffice. Thus a single
orbit test, of dimension at most `m * (D + 1) * (D + 1)`, controls the family
and also excludes all internal rounding ties.
-/

@[expose] public section
noncomputable section

namespace NilBohr.Alweiss

open ReverseModels SizeFunction WeightedMatrices PolynomialRounding

theorem degree_le_complexity (P : SpecialGP) : P.degree ≤ complexity P := by
  induction P with
  | atom a w hw => exact le_max_right _ _
  | nest a w hw Q ih => exact (Nat.add_le_add_left ih w).trans (le_max_right _ _)

theorem suffix_degree (P : SpecialGP) : (suffix P).degree ≤ P.degree := by
  cases P <;> simp [suffix, SpecialGP.degree]

theorem iterate_suffix_degree (P : SpecialGP) (j : ℕ) :
    (suffix^[j] P).degree ≤ P.degree := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact (suffix_degree _).trans ih

theorem safe_of_suffix_tests (P : SpecialGP) {d D : ℕ} (hD : P.degree ≤ D)
    (h : ∀ j : ℕ, j ≤ D → integerDistance ((suffix^[j] P).eval d) < 1/2) :
    Safe P d := by
  induction P generalizing D with
  | atom _ _ _ => trivial
  | nest a w hw Q ih =>
    simp only [SpecialGP.degree] at hD
    have hQ : Q.degree ≤ D - 1 := by omega
    have hall (j : ℕ) (hj : j ≤ D - 1) :
        integerDistance ((suffix^[j] Q).eval d) < 1/2 := by
      simpa only [Function.iterate_succ_apply, suffix] using h (j+1) (by omega)
    exact ⟨ih hQ hall, hall 0 (Nat.zero_le _)⟩

/-- Decode a simultaneous test with an explicit matrix dimension and weight
bound. Each proper tail avoids the discontinuities of nearest-integer rounding. -/
theorem bounded_decoder {m D : ℕ} (P : Fin m → SpecialGP) (hP : ∀ i, (P i).degree ≤ D) :
    ∃ n : ℕ, n ≤ m * (D+1) * (D+1) ∧
      ∃ (a : Fin n → ℕ) (B : Matrix (Fin n) (Fin n) ℝ),
      StrictMono a ∧ (∀ i, a i ≤ m * (D+1) * (D+1)) ∧ UnitUpper B ∧
      ∀ d : ℕ, 0 < d → ∀ ε : ℝ, 0 < ε →
        size (dilate a (d : ℝ) B) < (min (1/2) ε)^2 →
          ∀ i, Safe (P i) d ∧ integerDistance ((P i).eval d) < ε := by
  let e : Fin m × Fin (D+1) ≃ Fin (m * (D+1)) := finProdFinEquiv
  let Q : Fin (m * (D+1)) → SpecialGP :=
    fun v => suffix^[(e.symm v).2.val] (P (e.symm v).1)
  have hQ (v : Fin (m * (D+1))) : (Q v).degree ≤ D :=
    (iterate_suffix_degree _ _).trans (hP _)
  obtain ⟨n, hn, a, B, ha, hab, hB, hdecode⟩ := encoded_matrix_bound Q hQ
  refine ⟨n, hn, a, B, ha, hab, hB, ?_⟩
  intro d hd ε hε hsmall i
  let δ : ℝ := min (1/2) ε
  have hδ : 0 < δ := lt_min (by norm_num) hε
  obtain ⟨γ, hγ, hiγ, hc⟩ := correction_of_small_size _
    (LeadingCoefficientControl.unitUpper_dilate a _ _ hB) hδ hsmall
  have hc' : ∀ k l, k < l → |(dilate a (d : ℝ) B * γ) k l| < min (1/2) δ := by
    rw [min_eq_right (show δ ≤ 1/2 from min_le_left _ _)]
    exact hc
  have h := (hdecode d δ hd γ _ hγ hiγ rfl hc').2
  have htest (j : ℕ) (hj : j ≤ D) :
      integerDistance ((suffix^[j] (P i)).eval d) < min (1/2) ε := by
    simpa only [Q, Equiv.symm_apply_apply] using h (e (i, ⟨j,Nat.lt_succ_of_le hj⟩))
  exact ⟨safe_of_suffix_tests _ (hP i) (fun j hj => (lt_min_iff.mp (htest j hj)).1),
    (lt_min_iff.mp (htest 0 (Nat.zero_le _))).2⟩

end NilBohr.Alweiss
