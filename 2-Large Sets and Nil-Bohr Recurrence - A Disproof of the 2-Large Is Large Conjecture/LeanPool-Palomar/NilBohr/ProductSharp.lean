module

public import NilBohr.ProductRounding

/-!
# Proposition 3.7 on the full product

The same shell coloring, affine reparametrization and clearing factor
work for every coordinate, including across different block sizes.
-/

@[expose] public section
noncomputable section
namespace NilBohr.MatrixProduct

open Polynomial PolynomialRounding WeightedMatrices CanonicalRepresentative
open BoundedStepRounding MatrixPolynomialOscillation SharpMatrixApproximation
open PaperDilation (dilation clears)

variable {m : ℕ} {n : Fin m → ℕ}

/-- One affine change and one product lattice lift. -/
theorem bounded_step (n : Fin m → ℕ) (D M : ℕ) (hM : D + 2 ≤ M) :
    ∃ W : ℕ, 0 < W ∧
      ∀ a : Weights n, (∀ s, Monotone (a s)) → (∀ s i j, i < j → a s j - a s i ≤ D) →
      ∀ A : Curves n, ∀ hA : ∀ s, UnitUpper (A s), (∀ s, DegreeBound (a s) (A s)) →
        ∃ b q : ℕ, b < W ∧ 0 < q ∧ q < W ∧ b + (M - 1) * q < W ∧
          ∃ C Q : Curves n, (∀ s, UnitUpper (C s)) ∧ ∃ hQ : ∀ s, UnitUpper (Q s),
            (∀ s, DegreeBound (a s) (C s)) ∧ (∀ s, DegreeBound (a s) (Q s)) ∧
            (∀ s, IntegerValued (C s)) ∧ (∀ s, affine (A s) b q * C s = Q s) ∧
            (∀ k : ℕ, k < M → ∀ s i j, i < j → |evalMat (Q s) k i j| ≤ 1 / 2) ∧
            ∀ z : ℤ, size (curve Q hQ z) = size (curve A hA ((b : ℝ) + q * z)) := by
  let P : ℕ := 2 ^ (D + 3)
  have hP : 0 < P := by positivity
  obtain ⟨W,hW,hextract⟩ := product_box n P M hP (by omega)
  refine ⟨W,hW,?_⟩
  intro a ha hD A hA hdA
  let R (k : ℕ) (p : Coordinate n) :=
    PaperMatrix.rep (A p.1) (hA p.1) k p.2.val.1 p.2.val.2
  obtain ⟨b,q,hb,hq,hqW,hend,lo,hbox⟩ := hextract R
    (fun k p => rep_mem _ _ k _ _ p.2.property)
  let A' : Curves n := fun s => affine (A s) b q
  have hA' : ∀ s, UnitUpper (A' s) := fun s => unitUpper_affine _ (hA s) _ _
  have hsmall : (2 : ℝ) ^ (D + 1) * (1 / (P : ℝ)) < 1 := by
    rw [mul_one_div, div_lt_one (by exact_mod_cast hP)]
    simp only [P, Nat.cast_pow, Nat.cast_ofNat]
    exact pow_lt_pow_right₀ (by norm_num) (by omega)
  obtain ⟨C,Q,hC,hQ,hdC,hdQ,hiC,hprod,hm,_⟩ :=
    rounding_of_common_box a ha D M hD hM A' hA'
      (fun s => degreeBound_affine _ _ (hdA s) _ _) lo (1 / (P : ℝ))
      (by positivity) hsmall (by
        intro s i j hij k hk
        have h := hbox k hk ⟨s,⟨(i,j),hij⟩⟩
        change PaperMatrix.rep (affine (A s) b q) (unitUpper_affine _ (hA s) _ _) k i j ∈ _
        rw [rep_affine]
        simpa only [R,Nat.cast_add,Nat.cast_mul,mul_comm (q : ℝ) (k : ℝ)] using h)
  refine ⟨b,q,hb,hq,hqW,hend,C,Q,hC,hQ,hdC,hdQ,hiC,hprod,?_,?_⟩
  · intro k hk s i j hij
    rw [hm s k hk]
    have h := rep_mem _ (hA' s) k i j hij
    exact abs_le.mpr ⟨h.1,h.2.le⟩
  · intro z
    apply Finset.sum_congr rfl
    intro s _
    change SizeFunction.size (evalMat (Q s) z) =
      SizeFunction.size (evalMat (A s) ((b : ℝ) + q * z))
    rw [← hprod s, evalMat_mul]
    let hlat : SizeFunction.Lattice (n s) :=
      ⟨evalMat (C s) z, unitUpper_evalMat _ (hC s) z, hiC s z⟩
    rw [show evalMat (C s) (z : ℝ) = hlat.val from rfl, SizeFunction.size_mul_lattice]
    exact congrArg SizeFunction.size (evalMat_affine _ _ _ _)

/-- Proposition 3.7, including the exact dilation, threshold and constants. -/
theorem proposition_3_7 (n : Fin m → ℕ) (D r : ℕ) (hr : 1 ≤ r) :
    ∃ W : ℕ, 0 < W ∧ 0 < dilation D W ∧ ∃ h > (0 : ℝ),
      ∀ a : Weights n, (∀ s, StrictMono (a s)) → (∀ s i j, i < j → a s j - a s i ≤ D) →
      ∀ A : Curves n, ∀ hA : ∀ s, UnitUpper (A s), (∀ s, DegreeBound (a s) (A s)) →
      ∀ k : ℕ, 4 * W + 2 ≤ k → ∀ c : ℕ, c < r →
      (∀ j : ℕ, j < k → Int.floor (size (curve A hA j) / h) % (r : ℤ) ≠ c) →
      ∃ γ : Γ n, ∃ E : G n,
        (∀ s, dilate (a s) (dilation D W : ℝ) (extract (a s) (A s)) * (γ s).val =
          (E s).val) ∧
        ∀ s i j, i < j → let w := a s j - a s i; |(E s).val i j| ≤
            (((2 : ℝ) ^ w * (w : ℝ) ^ w / (w.factorial : ℝ)) * (3 / 4)) *
              (2 * (dilation D W : ℝ)) ^ w / (k : ℝ) ^ w := by
  obtain ⟨h,hh,M,hM,hcoeff⟩ := coefficient_bound n D r hr
  obtain ⟨W,hW,hround⟩ := bounded_step n D M hM
  let L := dilation D W
  refine ⟨W,hW,PaperDilation.dilation_pos _ _,h,hh,?_⟩
  intro a ha hD A hA hdA k hk c hc homit
  obtain ⟨b,q,hb,hq,hqW,_,C,Q,hC,hQ,hdC,hdQ,hiC,hprod,hsamples,hsize⟩ :=
    hround a (fun s => (ha s).monotone) hD A hA hdA
  let J := (k - 1 - b) / q
  obtain ⟨hJ,hlength,hindex⟩ := full_interval_bounds W k b q hk hb hq hqW
  have hJR : (0 : ℝ) < J := by exact_mod_cast hJ
  have hQdeg : Degrees Q D := fun s i j hij => (hdQ s i j).trans (hD s i j hij)
  have homitQ : ∀ j : ℕ, j ≤ Nat.floor (J : ℝ) →
      Int.floor (size (curve Q hQ j) / h) % (r : ℤ) ≠ c := by
    intro j hj
    have hjJ : j ≤ J := by simpa using hj
    have heq : size (curve Q hQ j) = size (curve A hA ((b + q * j : ℕ) : ℝ)) := by
      simpa only [Int.cast_natCast, Nat.cast_add, Nat.cast_mul] using hsize (j : ℤ)
    rw [heq]
    exact homit (b + q * j) (hindex j hjJ)
  obtain ⟨z,hzdiv,hzq⟩ := clears D W q hq hqW.le
  have hzqR : (z : ℝ) * (q : ℝ) = (L : ℝ) := by exact_mod_cast hzq
  have hDall : ∀ s i j, a s j - a s i ≤ D := by
    intro s i j
    by_cases hij : i < j
    · exact hD s i j hij
    · have hji := (ha s).monotone (le_of_not_gt hij)
      omega
  let γ : Γ n := fun s => ⟨dilate (a s) z (extract (a s) (C s)),
    LeadingCoefficientControl.unitUpper_dilate _ _ _
      (LeadingCoefficientControl.unitUpper_extract _ _ (hC s)),
    LeadingCoefficientControl.dilate_extract_integral _ _ (hdC s) (hiC s) D z (hDall s) hzdiv⟩
  let E : G n := fun s => ⟨dilate (a s) z (extract (a s) (Q s)),
    LeadingCoefficientControl.unitUpper_dilate _ _ _
      (LeadingCoefficientControl.unitUpper_extract _ _ (hQ s))⟩
  refine ⟨γ,E,?_,?_⟩
  · intro s
    have heq := LeadingCoefficientControl.extracted_factorization (a s) (ha s).monotone
      (A s) (C s) (Q s) (hA s).1 (hC s).1 (hdA s) (hdC s) (b : ℝ) (q : ℝ) (z : ℝ)
      (by exact_mod_cast (Nat.ne_of_gt hq)) (hprod s)
    simpa only [hzqR] using heq
  · intro s i j hij
    let w := a s j - a s i
    have hbound := hcoeff Q hQ hQdeg J hJR hsamples c hc homitQ s i j hij w
      (Nat.sub_pos_of_lt (ha s hij)) (hdQ s i j)
    exact sharp_dilated_decay k J q z L w (by omega) hJ hlength hzq
      (extract (a s) (Q s) i j)
      (((2 : ℝ) ^ w * (w : ℝ) ^ w / (w.factorial : ℝ)) * (3 / 4)) (by positivity) hbound

end NilBohr.MatrixProduct
