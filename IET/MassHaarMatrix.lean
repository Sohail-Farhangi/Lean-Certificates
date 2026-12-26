module

public import IET.MassHaar

/-! # Haar mass of the full normalized prefix matrix -/

@[expose] public section
noncomputable section
namespace IET.Mass

open IET.Boundary IET.Prefix IET.Hierarchy MeasureTheory
open scoped Topology ComplexConjugate

variable {Γ Δ ι : Type*} [AddCommGroup Γ] [AddCommGroup Δ] [DecidableEq ι] [Fintype ι]

omit [DecidableEq ι] in
theorem size_sq (B : Matrix ι ι ℂ) {w v : ι → ℝ} {b : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i) (hb : 0 ≤ b) :
    size B w v b ^ 2 = ∑ i, ∑ j, w j / (b * v i) * ‖B j i‖ ^ 2 := by
  apply Real.sq_sqrt
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (div_nonneg (hw j) (mul_nonneg hb (hv i))) (sq_nonneg _)

variable {m : Measure (Phase Γ)} [IsProbabilityMeasure m] [m.IsMulLeftInvariant]

/-- The squared Frobenius norm has mean equal to the alphabet size
in each conditional Haar fibre, with no averaging over the twist. -/
theorem haar_mass (π : Δ →+ Γ) (θ : Phase Δ) (g : ι → Δ) (r : Γ →+ ℝ)
    (hr : Function.Injective r) (hg : ∀ i, 0 < r (π (g i))) (A : ι → List ι)
    {w v : ι → ℝ} {b : ℝ} (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 < v i) (hb : 0 < b)
    (hp : ∀ i, ∑ j, w j / b * ((A j).count i : ℝ) = v i) :
    (∫ χ, frob (normalized (product π θ χ g A) w v b) ^ 2 ∂m) = Fintype.card ι := by
  have hvi (i : ι) : 0 ≤ v i := (hv i).le
  simp_rw [frob_normalized _ hw hvi hb.le, size_sq _ hw hvi hb.le]
  have hi (i j : ι) :
      Integrable (fun χ => w j / (b * v i) * ‖product π θ χ g A j i‖ ^ 2) m :=
    (prefixRow_sq_integrable π θ g (A j) 0 i).const_mul _
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  refine (Finset.sum_congr rfl (g := fun _ => (1 : ℝ)) ?_).trans (by simp)
  intro i _
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  have he (j : ι) : (∫ χ, w j / (b * v i) * ‖product π θ χ g A j i‖ ^ 2 ∂m) =
      (w j / b * ((A j).count i : ℝ)) / v i := by
    rw [integral_const_mul]
    change w j / (b * v i) * (∫ χ, ‖prefixRow π θ g (A j) 0 i χ‖ ^ 2 ∂m) = _
    rw [prefixRow_mass π θ g r hr hg]
    ring
  simp_rw [he]
  rw [← Finset.sum_div, hp i, div_self (hv i).ne']

theorem haar_mass_tower (π : Δ →+ Γ) (θ : Phase Δ) (g : ι → Δ) (r : Γ →+ ℝ)
    (hr : Function.Injective r) (hg : ∀ i, 0 < r (π (g i)))
    {f : ℕ → ι → List ι} {p : ℕ → ι → ℝ} (hp : Widths f p)
    (hv : ∀ i, 0 < p 0 i) (n : ℕ) {b : ℝ} (hb : 0 < b) :
    (∫ χ, frob (normalized (product π θ χ g (towerWords f n))
      (fun j => b * p n j) (p 0) b) ^ 2 ∂m) = Fintype.card ι := by
  apply haar_mass π θ g r hr hg _ (fun i => mul_nonneg hb.le (hp.1 n i)) hv hb
  intro i
  simpa only [mul_div_cancel_left₀ _ hb.ne'] using hp.all_levels i n

end IET.Mass
end
