module

public import IET.MassFrobenius
public import IET.HierarchyCovariance

/-! # Exact conditional second moment by orthogonality of distinct starts

A row is expanded one letter at a time. After extracting the first
letter every remaining phase has strictly positive clock, so its
mean is zero. The induction counts exactly the number of occurrences.
-/

@[expose] public section
noncomputable section
namespace IET.Mass

open IET.Boundary IET.Prefix IET.Hierarchy MeasureTheory
open scoped Topology ComplexConjugate

variable {Γ Δ ι : Type*} [AddCommGroup Γ] [AddCommGroup Δ] [DecidableEq ι]

def prefixRow (π : Δ →+ Γ) (θ : Phase Δ) (g : ι → Δ) (w : List ι)
    (b : Δ) (i : ι) (χ : Phase Γ) : ℂ :=
  row g (fun v => phase π θ χ (.ofAdd v)) w b i

theorem prefixRow_cons (π : Δ →+ Γ) (θ : Phase Δ) (g : ι → Δ) (a : ι) (w : List ι)
    (b : Δ) (i : ι) (χ : Phase Γ) :
    prefixRow π θ g (a :: w) b i χ =
      (if a = i then twist θ b * wave (π b) χ else 0) + prefixRow π θ g w (b + g a) i χ := by
  rw [prefixRow, row_cons]
  rfl

theorem prefixRow_continuous (π : Δ →+ Γ) (θ : Phase Δ) (g : ι → Δ) (w : List ι)
    (b : Δ) (i : ι) : Continuous (prefixRow π θ g w b i) := by
  induction w generalizing b with
  | nil =>
    have he : prefixRow π θ g [] b i = fun _ => 0 := by
      ext χ
      simp [prefixRow, row, starts]
    rw [he]
    exact continuous_const
  | cons a w ih =>
    have he := funext (prefixRow_cons π θ g a w b i)
    rw [he]
    by_cases ha : a = i
    · simp only [ite_eq_left ha]
      exact (continuous_const.mul (wave (π b)).continuous).add (ih _)
    · simp only [ite_eq_right ha, zero_add]
      exact ih _

theorem prefixRow_norm (π : Δ →+ Γ) (θ : Phase Δ) (g : ι → Δ) (w : List ι)
    (b : Δ) (i : ι) (χ : Phase Γ) :
    ‖prefixRow π θ g w b i χ‖ = ‖prefixRow π θ g w 0 i χ‖ := by
  have hmul (x y : Δ) : phase π θ χ (.ofAdd (x + y)) =
      phase π θ χ (.ofAdd x) * phase π θ χ (.ofAdd y) := by
    rw [ofAdd_add, map_mul]
  have he := row_shift g (fun v => phase π θ χ (.ofAdd v)) hmul w b 0 i
  rw [add_zero] at he
  unfold prefixRow
  rw [he, norm_mul]
  change ‖wave b θ * wave (π b) χ‖ * _ = _
  rw [norm_mul, wave_unit, wave_unit, one_mul, one_mul]

variable {m : Measure (Phase Γ)} [IsProbabilityMeasure m]

theorem prefixRow_integrable (π : Δ →+ Γ) (θ : Phase Δ) (g : ι → Δ) (w : List ι)
    (b : Δ) (i : ι) : Integrable (prefixRow π θ g w b i) m :=
  (prefixRow_continuous π θ g w b i).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem prefixRow_sq_integrable (π : Δ →+ Γ) (θ : Phase Δ) (g : ι → Δ) (w : List ι)
    (b : Δ) (i : ι) : Integrable (fun χ => ‖prefixRow π θ g w b i χ‖ ^ 2) m :=
  ((prefixRow_continuous π θ g w b i).norm.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

variable [m.IsMulLeftInvariant]

theorem prefixRow_mean (π : Δ →+ Γ) (θ : Phase Δ) (g : ι → Δ) (r : Γ →+ ℝ)
    (hr : Function.Injective r) (hg : ∀ i, 0 < r (π (g i))) (w : List ι)
    (b : Δ) (hb : 0 < r (π b)) (i : ι) : (∫ χ, prefixRow π θ g w b i χ ∂m) = 0 := by
  induction w generalizing b with
  | nil => simp [prefixRow, row, starts]
  | cons a w ih =>
    have hpos : 0 < r (π (b + g a)) := by simpa using add_pos hb (hg a)
    simp_rw [prefixRow_cons]
    by_cases ha : a = i
    · simp only [ite_eq_left ha]
      have hi : Integrable (fun χ => twist θ b * wave (π b) χ) m :=
        ((wave (π b)).continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).const_mul _
      have hn : π b ≠ 0 := fun h => by simp [h] at hb
      rw [integral_add hi (prefixRow_integrable _ _ _ _ _ _), integral_const_mul,
        integral_wave r hr (π b) hn, ih _ hpos, mul_zero, add_zero]
    · simp only [ite_eq_right ha, zero_add]
      exact ih _ hpos

theorem norm_one_add_sq (z : ℂ) : ‖1 + z‖ ^ 2 = 1 + 2 * z.re + ‖z‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.one_re, Complex.one_im]
  ring

theorem prefixRow_mass (π : Δ →+ Γ) (θ : Phase Δ) (g : ι → Δ) (r : Γ →+ ℝ)
    (hr : Function.Injective r) (hg : ∀ i, 0 < r (π (g i))) (w : List ι) (i : ι) :
    (∫ χ, ‖prefixRow π θ g w 0 i χ‖ ^ 2 ∂m) = (w.count i : ℝ) := by
  induction w with
  | nil => simp [prefixRow, row, starts]
  | cons a w ih =>
    have hmass : (∫ χ, ‖prefixRow π θ g w (g a) i χ‖ ^ 2 ∂m) = (w.count i : ℝ) := by
      simpa only [prefixRow_norm π θ g w (g a)] using ih
    simp only [prefixRow_cons, List.count_cons, beq_iff_eq, zero_add]
    by_cases ha : a = i
    · simp only [ite_eq_left ha, twist, map_zero, wave_zero, mul_one, norm_one_add_sq]
      have hi : Integrable (fun χ => 2 * (prefixRow π θ g w (g a) i χ).re) m :=
        (prefixRow_integrable π θ g w (g a) i).re.const_mul _
      have hreal : (∫ χ, (prefixRow π θ g w (g a) i χ).re ∂m) =
          (∫ χ, prefixRow π θ g w (g a) i χ ∂m).re :=
        integral_re (prefixRow_integrable _ _ _ _ _ _)
      rw [integral_add ((integrable_const _).fun_add hi) (prefixRow_sq_integrable _ _ _ _ _ _),
        integral_add (integrable_const _) hi, integral_const_mul,
        hreal,
        prefixRow_mean π θ g r hr hg w (g a) (hg a) i, hmass]
      simp [add_comm]
    · simpa only [ite_eq_right ha, zero_add, add_zero] using hmass

end IET.Mass
end
