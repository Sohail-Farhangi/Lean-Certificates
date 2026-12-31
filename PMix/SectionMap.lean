module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Projective induction branches preserve dimension

The inverse matrix need not preserve the positive cone. Its normalization
denominator is nonzero on the image itself; differentiability there suffices
for the reverse Hausdorff dimension inequality. No regularity of the subset of
the length simplex and no uniform distortion estimate are required.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Matrix

namespace PMix.SectionMap

variable {k : ℕ}

def simplex (k : ℕ) : Set (Fin k → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

def mass (A : Matrix (Fin k) (Fin k) ℝ) (x : Fin k → ℝ) : ℝ :=
  ∑ i, (A *ᵥ x) i

def project (A : Matrix (Fin k) (Fin k) ℝ) (x : Fin k → ℝ) : Fin k → ℝ :=
  (mass A x)⁻¹ • (A *ᵥ x)

variable {A B : Matrix (Fin k) (Fin k) ℝ}
variable {s : Set (Fin k → ℝ)} {x : Fin k → ℝ}

theorem mass_as_column_sum (A : Matrix (Fin k) (Fin k) ℝ) (x : Fin k → ℝ) :
    mass A x = ∑ j, (∑ i, A i j) * x j := by
  unfold mass Matrix.mulVec dotProduct
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul]

theorem mass_pos (hcol : ∀ j, 0 < ∑ i, A i j) (hx : x ∈ simplex k) :
    0 < mass A x := by
  have hp : ∃ j, 0 < x j := by
    by_contra h
    have hn (j) : x j = 0 :=
      le_antisymm (le_of_not_gt fun hj => h ⟨j, hj⟩) (hx.1 j)
    have hs := hx.2
    simp [hn] at hs
  obtain ⟨j, hj⟩ := hp
  rw [mass_as_column_sum]
  exact Finset.sum_pos' (fun i _ => mul_nonneg (hcol i).le (hx.1 i))
    ⟨j, Finset.mem_univ _, mul_pos (hcol j) hj⟩

theorem mapsTo_project (ha : ∀ i j, 0 ≤ A i j) (hcol : ∀ j, 0 < ∑ i, A i j) :
    MapsTo (project A) (simplex k) (simplex k) := by
  intro x hx
  have hm := mass_pos hcol hx
  constructor
  · intro i
    unfold project Matrix.mulVec dotProduct
    rw [Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg (inv_pos.mpr hm).le
      (Finset.sum_nonneg fun j _ => mul_nonneg (ha i j) (hx.1 j))
  · simp only [project, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hm.ne'

theorem differentiableAt_project (hm : mass A x ≠ 0) :
    DifferentiableAt ℝ (project A) x := by
  have hf : DifferentiableAt ℝ (fun y => A *ᵥ y) x := by
    unfold Matrix.mulVec dotProduct
    fun_prop
  have hg : DifferentiableAt ℝ (mass A) x := by
    unfold mass Matrix.mulVec dotProduct
    fun_prop
  exact (hg.inv hm).smul hf

theorem dimH_project_le (hs : ∀ x ∈ s, mass A x ≠ 0) : dimH (project A '' s) ≤ dimH s := by
  have hd : DifferentiableOn ℝ (project A) s :=
    fun x hx => (differentiableAt_project (hs x hx)).differentiableWithinAt
  exact hd.dimH_image_le

theorem mass_inverse (hBA : B * A = 1) (hx : ∑ i, x i = 1) :
    mass B (project A x) = (mass A x)⁻¹ := by
  change (∑ i, (B *ᵥ ((mass A x)⁻¹ • (A *ᵥ x))) i) = _
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec]
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hx, mul_one]

theorem project_inverse (hBA : B * A = 1) (hx : ∑ i, x i = 1) (hm : mass A x ≠ 0) :
    project B (project A x) = x := by
  change (mass B (project A x))⁻¹ • (B *ᵥ ((mass A x)⁻¹ • (A *ᵥ x))) = x
  rw [mass_inverse hBA hx, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hBA,
    Matrix.one_mulVec, inv_smul_smul₀ (inv_ne_zero hm)]

theorem dimH_project_of_leftInverse (hBA : B * A = 1)
    (hs : ∀ x ∈ s, (∑ i, x i = 1) ∧ mass A x ≠ 0) :
    dimH (project A '' s) = dimH s := by
  refine le_antisymm (dimH_project_le fun x hx => (hs x hx).2) ?_
  have hm : ∀ y ∈ project A '' s, mass B y ≠ 0 := by
    rintro _ ⟨x, hx, rfl⟩
    rw [mass_inverse hBA (hs x hx).1]
    exact inv_ne_zero (hs x hx).2
  have hi : s ⊆ project B '' (project A '' s) := by
    intro x hx
    exact ⟨_, mem_image_of_mem _ hx, project_inverse hBA (hs x hx).1 (hs x hx).2⟩
  exact (dimH_mono hi).trans (dimH_project_le hm)

/-- Only strict positivity of column sums is needed to control the denominator.
Entrywise nonnegativity is needed for `mapsTo_project`, not for this equality. -/
theorem dimH_project (hA : IsUnit A) (hcol : ∀ j, 0 < ∑ i, A i j)
    (hs : s ⊆ simplex k) : dimH (project A '' s) = dimH s := by
  obtain ⟨a, rfl⟩ := hA
  apply dimH_project_of_leftInverse a.inv_val
  exact fun x hx => ⟨(hs hx).2, (mass_pos hcol (hs hx)).ne'⟩

theorem project_section (hA : IsUnit A) (ha : ∀ i j, 0 ≤ A i j)
    (hcol : ∀ j, 0 < ∑ i, A i j) (hs : s ⊆ simplex k) :
    project A '' s ⊆ simplex k ∧ dimH (project A '' s) = dimH s :=
  ⟨((mapsTo_project ha hcol).mono_left hs).image_subset, dimH_project hA hcol hs⟩

end PMix.SectionMap
