module

public import IET.LocalMap

/-!
# Adjoint on tower levels

A transported test is an indicator in the application. Only its transport
and the exact vector partition of each letter are needed. We keep all sums
in L² until the last step; thus the displayed identities for representatives
are almost-everywhere identities.
-/

@[expose] public section
noncomputable section

namespace IET.Local

open MeasureTheory IET.Boundary IET.Clock IET.Hierarchy IET.Prefix
open ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate

variable {H Δ ι : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [AddCommGroup Δ]
  {ν : Measure (Phase Δ)}

/-- A tower bottom and successive levels read off the word under
the specified transport relation. -/
def Reads (step : ι → H → H → Prop) (next : H → H) : List ι → H → Prop
  | [], _ => True
  | a::w, s => step a s (next s) ∧ Reads step next w (next s)

variable [DecidableEq ι]

/-- Sum of the tests in a single tower labeled by one letter. -/
def marked (next : H → H) : List ι → H → ι → H
  | [], _, _ => 0
  | a::w, s, i => (if a = i then s else 0) + marked next w (next s) i

variable [CompleteSpace H] {step : ι → H → H → Prop} {g : ι → Δ}
  {T : Lp ℂ 2 ν →L[ℂ] H}

omit [DecidableEq ι] in
/-- Passing to the adjoint introduces the *inverse* character. -/
theorem Transport.step_ae (hT : Transport step g T) {i : ι} {s t : H} (h : step i s t) :
    ∀ᵐ χ ∂ν, adjoint T t χ = conj (wave (g i) χ) * adjoint T s χ := by
  have he : adjoint T t = phaseShift ν (-(g i)) (adjoint T s) := by
    apply ext_inner_right ℂ
    intro p
    have hinv : phaseShift ν (g i) (phaseShift ν (-(g i)) (adjoint T s)) = adjoint T s := by
      apply Lp.ext
      filter_upwards [phaseShift_ae ν (g i) (phaseShift ν (-(g i)) (adjoint T s)),
        phaseShift_ae ν (-(g i)) (adjoint T s)] with χ h₁ h₂
      rw [h₁, h₂, ← mul_assoc, ← wave_add, add_neg_cancel, wave_zero, one_mul]
    rw [adjoint_inner_left, ← hT i s t h, ← adjoint_inner_left]
    exact (congrArg (fun x => ⟪x, phaseShift ν (g i) p⟫_ℂ) hinv.symm).trans
      ((phaseShift ν (g i)).inner_map_map _ _)
  rw [he]
  simpa only [wave_neg] using phaseShift_ae ν (-(g i)) (adjoint T s)

/-- Prefix product for all occurrences of a letter in a tower. -/
theorem Transport.marked_ae (hT : Transport step g T) {next : H → H}
    {w : List ι} {s : H} (h : Reads step next w s) (i : ι) :
    ∀ᵐ χ ∂ν, adjoint T (marked next w s i) χ =
      conj (row g (twist χ) w 0 i) * adjoint T s χ := by
  induction w generalizing s with
  | nil =>
    filter_upwards [Lp.coeFn_zero ℂ 2 ν] with χ hχ
    simp only [marked, map_zero, hχ]; simp [row, starts]
  | cons a w ih =>
    rw [Reads] at h
    rw [marked, map_add]
    have ht : ∀ᵐ χ ∂ν, adjoint T (if a = i then s else 0) χ =
        if a = i then adjoint T s χ else 0 := by
      filter_upwards [Lp.coeFn_zero ℂ 2 ν] with χ hχ
      split
      · rfl
      · rw [map_zero, hχ]; rfl
    filter_upwards [hT.step_ae h.1, ih h.2, ht,
      Lp.coeFn_add (adjoint T (if a = i then s else 0))
        (adjoint T (marked next w (next s) i))] with χ hstep htail htop hsum
    have he := row_shift g (twist χ) (fun x y => wave_add x y χ) w (g a) 0 i
    rw [add_zero] at he
    rw [hsum, Pi.add_apply, htop, htail, hstep, row_cons, zero_add, he]
    by_cases h' : a = i <;> simp [h', twist, wave_zero] <;> ring

variable [Fintype ι] [IsFiniteMeasure ν]

/-- The identical family of initial adjoints works at every depth. -/
theorem Transport.tower_data (hT : Transport step g T)
    (letter : ι → H) (bottom : ℕ → ι → H) (word : ℕ → ι → List ι)
    (next : H → H) (b : ℕ → ℝ)
    (hn : ∃ i, ⟪letter i, T (phaseVec ν 0)⟫_ℂ ≠ 0)
    (hr : ∀ n j, Reads step next (word n j) (bottom n j))
    (partition : ∀ n i, letter i = ∑ j, marked next (word n j) (bottom n j) i)
    (hb : ∀ n, 0 ≤ b n) (hm : ∀ n, b n * ∑ j, ‖bottom n j‖ ^ 2 ≤ 1) :
    ∃ (k : ι → Lp ℂ 2 ν) (kn : ℕ → ι → Lp ℂ 2 ν), (∃ i, k i ≠ 0) ∧
      (∀ n, ∀ᵐ χ ∂ν, ∀ i, k i χ = ∑ j, conj (matrix g (twist χ) (word n) j i) * kn n j χ) ∧
      (∀ n, b n * ∑ j, ‖kn n j‖ ^ 2 ≤ ‖T‖ ^ 2) := by
  refine ⟨fun i => adjoint T (letter i), fun n j => adjoint T (bottom n j), ?_, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := hn
    refine ⟨i, fun h => hi ?_⟩
    change adjoint T (letter i) = 0 at h
    rw [← adjoint_inner_left, h, inner_zero_left]
  · intro n
    apply ae_all_iff.mpr
    intro i
    dsimp only
    rw [partition n i, map_sum]
    filter_upwards [ae_all_iff.mpr (fun j => hT.marked_ae (hr n j) i),
      Lp.coeFn_finsetSum Finset.univ (fun j => adjoint T (marked next (word n j) (bottom n j) i))]
      with χ hrow hsum
    rw [hsum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => hrow j
  · intro n
    calc
      _ ≤ b n * ∑ j, ‖T‖ ^ 2 * ‖bottom n j‖ ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (hb n)
        apply Finset.sum_le_sum
        intro j _
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (by
          simpa only [LinearIsometryEquiv.norm_map] using
            (adjoint T).le_opNorm (bottom n j)) 2
      _ = ‖T‖ ^ 2 * (b n * ∑ j, ‖bottom n j‖ ^ 2) := by rw [← Finset.mul_sum, mul_left_comm]
      _ ≤ ‖T‖ ^ 2 := mul_le_of_le_one_right (sq_nonneg _) (hm n)

end IET.Local

end
