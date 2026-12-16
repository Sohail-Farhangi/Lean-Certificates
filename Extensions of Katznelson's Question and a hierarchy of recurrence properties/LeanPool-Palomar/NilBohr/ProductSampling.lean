module

public import NilBohr.ProductVariation

/-!
# Common sampling and confinement across all blocks

We apply compactness to the coefficient chart with one coordinate for
each strictly upper entry of each block. The shell is determined by the
sum of all block sizes, so the mesh threshold works for this single
coloring of the product.
-/

@[expose] public section
noncomputable section
namespace NilBohr.MatrixProduct

open Polynomial PolynomialRounding MatrixPolynomialOscillation
open ActualSizeColoring (matrixCoefficients coefficientCurve_matrixCoefficients
  matrixCoordinates coordinateMatrix_matrixCoordinates)

variable {m : ℕ} {n : Fin m → ℕ}

def point (x : Coordinate n → ℝ) : G n :=
  fun s => ⟨coordinateMatrix (fun i => x ⟨s,i⟩), unitUpper_coordinateMatrix _⟩

theorem point_injective : Function.Injective (point (n := n)) := by
  intro x y he
  funext ⟨s,i⟩
  have hh := congrArg Subtype.val (congrFun he s)
  change coordinateMatrix (fun u : OffDiagonal (n s) => x ⟨s,u⟩) =
    coordinateMatrix (fun u : OffDiagonal (n s) => y ⟨s,u⟩) at hh
  exact congrFun (coordinateMatrix_injective hh) i

theorem continuous_point (n : Fin m → ℕ) : Continuous (point (n := n)) := by
  apply continuous_pi
  intro s
  apply Continuous.subtype_mk
  have h : Continuous (fun x : Coordinate n → ℝ => fun u : OffDiagonal (n s) => x ⟨s,u⟩) :=
    continuous_pi fun u => continuous_apply (⟨s,u⟩ : Coordinate n)
  exact continuous_coordinateMatrix.comp h

def coordinateSize (x : Coordinate n → ℝ) := size (point x)

theorem continuous_coordinateSize (n : Fin m → ℕ) : Continuous (coordinateSize (n := n)) :=
  (continuous_size n).comp (continuous_point n)

theorem normalized_varies (D : ℕ) (ρ : ℝ) (hρ : 0 < ρ)
    (a : Coordinate n → Fin (D + 1) → ℝ) (ha : a ∈ normalizedPolynomialCurves D ρ) :
    ∃ u ∈ Set.Icc (0 : ℝ) 1, ∃ v ∈ Set.Icc (0 : ℝ) 1,
      coordinateSize (coefficientCurve D a u) ≠ coordinateSize (coefficientCurve D a v) := by
  let Q : Curves n := fun s => coefficientMatrix D (fun i => a ⟨s,i⟩)
  have hQ : ∀ s, UnitUpper (Q s) := fun _ => unitUpper_coordinateMatrix _
  have hcurve (t : ℝ) : curve Q hQ t = point (coefficientCurve D a t) := by
    funext s
    apply Subtype.ext
    exact evalMat_coefficientMatrix D (fun i => a ⟨s,i⟩) t
  have huv : curve Q hQ 0 ≠ curve Q hQ 1 := by
    rw [hcurve, hcurve]
    intro he
    have hnorm := ha.2
    rw [point_injective he, sub_self, norm_zero] at hnorm
    linarith
  simpa only [hcurve, coordinateSize] using size_varies Q hQ huv zero_lt_one

def entries (A : G n) (p : Coordinate n) : ℝ := (A p.1).val p.2.val.1 p.2.val.2

theorem point_entries (A : G n) : point (entries A) = A := by
  funext s
  apply Subtype.ext
  exact coordinateMatrix_matrixCoordinates _ (A s).property

def coeffs (D : ℕ) (Q : Curves n) (p : Coordinate n) :=
  matrixCoefficients D (Q p.1) p.2

def Degrees (Q : Curves n) (D : ℕ) : Prop :=
  ∀ s i j, i < j → (Q s i j).natDegree ≤ D

theorem coeffs_eval {D : ℕ} (Q : Curves n) (hQ : ∀ s, UnitUpper (Q s))
    (hd : Degrees Q D) (t : ℝ) :
    coefficientCurve D (coeffs D Q) t = entries (curve Q hQ t) := by
  funext ⟨s,i⟩
  exact congrFun (coefficientCurve_matrixCoefficients D (Q s) (hd s) t) i

theorem coeffs_size {D : ℕ} (Q : Curves n) (hQ : ∀ s, UnitUpper (Q s))
    (hd : Degrees Q D) (t : ℝ) :
    coordinateSize (coefficientCurve D (coeffs D Q) t) = size (curve Q hQ t) := by
  rw [coordinateSize, coeffs_eval Q hQ hd, point_entries]

/-- Lemma 3.5 with the family (3.16) in the product group and the
actual size (3.15). The norm is the maximum absolute coordinate. -/
theorem uniform_sampling (n : Fin m → ℕ) (D r : ℕ) (hr : 1 ≤ r) :
    ∃ h > (0 : ℝ), ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ Q : Curves n, ∀ hQ : ∀ s, UnitUpper (Q s),
      Degrees Q D →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ‖entries (curve Q hQ t)‖ ≤ 1) →
      ‖entries (curve Q hQ 1) - entries (curve Q hQ 0)‖ = 1 / 4 →
      ∀ T : ℝ, T₀ ≤ T → ∀ c : ℕ, c < r →
        ∃ j : ℕ, j ≤ Nat.floor T ∧
          Int.floor (size (curve Q hQ ((j : ℝ) / T)) / h) % (r : ℤ) = c := by
  obtain ⟨h,hh,T₀,hT,hs⟩ := normalized_family_uniform_sampling D (1/4) coordinateSize
    (continuous_coordinateSize n) (normalized_varies D _ (by norm_num)) r hr
  refine ⟨h, hh, T₀, hT, ?_⟩
  intro Q hQ hd hb he T hT' c hc
  have hmem : coeffs D Q ∈ normalizedPolynomialCurves D (1/4) := by
    constructor
    · simpa only [coeffs_eval Q hQ hd] using hb
    · rw [coeffs_eval Q hQ hd, coeffs_eval Q hQ hd, he]
  simpa only [coeffs_size Q hQ hd] using hs (coeffs D Q) hmem T hT' c hc

/-- The common real-interval bound and the resulting coefficient bound
used after the auxiliary van der Waerden step. -/
theorem coefficient_bound (n : Fin m → ℕ) (D r : ℕ) (hr : 1 ≤ r) :
    ∃ h > (0 : ℝ), ∃ M : ℕ, D + 2 ≤ M ∧
      ∀ Q : Curves n, ∀ hQ : ∀ s, UnitUpper (Q s), Degrees Q D → ∀ J : ℝ, 0 < J →
        (∀ k : ℕ, k < M → ∀ s i j, i < j → |evalMat (Q s) k i j| ≤ 1 / 2) →
        ∀ c : ℕ, c < r →
          (∀ j : ℕ, j ≤ Nat.floor J →
            Int.floor (size (curve Q hQ j) / h) % (r : ℤ) ≠ c) →
          ∀ s i j, i < j → ∀ w : ℕ, 0 < w → (Q s i j).natDegree ≤ w →
            |(Q s i j).coeff w| ≤
              ((2 : ℝ) ^ w * (w : ℝ) ^ w / (w.factorial : ℝ)) * (3 / 4) / J ^ w := by
  obtain ⟨h, hh, M, hM, hconf⟩ := polynomial_curve_confinement_from_omitted_color
    D (1/4) (by norm_num) (by norm_num) coordinateSize (continuous_coordinateSize n)
    (normalized_varies D _ (by norm_num)) r hr
  refine ⟨h, hh, M, hM, ?_⟩
  intro Q hQ hd J hJ hs c hc ho s i j hij w hw hdw
  have hs' : ∀ k : ℕ, k < M → ‖coefficientCurve D (coeffs D Q) k‖ ≤ 1 / 2 := by
    intro k hk
    rw [coeffs_eval Q hQ hd]
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)).mpr
    intro p
    exact hs k hk p.1 p.2.val.1 p.2.val.2 p.2.property
  have ho' : ∀ j : ℕ, j ≤ Nat.floor J →
      Int.floor (coordinateSize (coefficientCurve D (coeffs D Q) j) / h) % (r : ℤ) ≠ c := by
    simpa only [coeffs_size Q hQ hd] using ho
  apply abs_coeff_le_of_bounded_interval (Q s i j) w hdw hw J (3 / 4) hJ
  intro t ht
  have hb := hconf (coeffs D Q) J hs' c hc ho' t ht
  rw [coeffs_eval Q hQ hd, show (1/2 : ℝ) + 1/4 = 3/4 by norm_num] at hb
  exact (norm_le_pi_norm (entries (curve Q hQ t)) ⟨s, ⟨(i,j),hij⟩⟩).trans hb

end NilBohr.MatrixProduct
