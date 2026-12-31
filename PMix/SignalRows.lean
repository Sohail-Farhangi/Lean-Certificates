module

public import PMix.Sieve

/-! # Arbitrary unions of levels and their Fourier rows -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Columns PMix.Tree Matrix Finset PMix.Motion PMix.Sampling
open MeasureTheory Filter PMix.Cascade PMix.Cuts PMix.Tower
open scoped Classical
namespace PMix.Reversal.Chain

variable {n : ℕ} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain x D δ σ h ω)


variable {p q a u : ℕ} {I J : Fin (n+2)}



variable {l : ℕ}


variable {E : Set ℝ}


def matrixRow (E : Set ℝ) (t : ℝ) (q : ℕ) (J _I : Fin (n+2)) : ℂ :=
    P.signal E t q J / P.clock q J

theorem matrix_entry (E : Set ℝ) (q : ℕ) (t : ℝ) (J I : Fin (n+2)) :
    ∑ v ∈ P.sieve E q J, phase (t*v) =
      (P.clock q J:ℂ) * P.matrixRow E t q J I / ((1:ℕ):ℂ) := by
  have h : (P.clock q J:ℂ) ≠ 0 := by
    exact_mod_cast (show 0 < P.clock q J from P.parts.pos q J).ne'
  rw [Nat.cast_one,div_one,matrixRow,mul_div_cancel₀ _ h]
  rfl

theorem matrix_factor (he : (P.level p).Names (flag E)) {s : ℕ} (hs : p ≤ s) (hq : s ≤ q)
    (t : ℝ) (J : Fin (n+2)) :
    P.matrixRow E t q J =
      ((P.parts.tile hq J).stack (P.parts.pos q J)).push t (P.matrixRow E t s) := by
  funext I
  rw [matrixRow,P.signal_factor he hs hq,sum_div,Stack.push,Finset.sum_apply]
  refine sum_congr rfl fun u _ ↦ ?_
  let W := P.parts.tile hq J
  have h₁ : (P.clock s (W.label u):ℂ) ≠ 0 := by
    exact_mod_cast (show 0 < P.clock s (W.label u) from P.parts.pos _ _).ne'

  have h₂ : (P.clock q J:ℂ) ≠ 0 := by
    exact_mod_cast (show 0 < P.clock q J from P.parts.pos _ _).ne'
  simp only [Stack.term,Tiling.stack,Pi.smul_apply,smul_eq_mul,matrixRow,Complex.ofReal_div,
    Complex.ofReal_natCast]
  unfold W at h₁
  change _ = (P.clock s ((P.parts.tile hq J).label u):ℂ) / P.clock q J * phase (t*u) *
      (P.signal E t s ((P.parts.tile hq J).label u) / P.clock s ((P.parts.tile hq J).label u))
  field_simp

theorem signal_cap (E : Set ℝ) (q : ℕ) :
    Capped (fun t ↦ P.matrixRow E t q) (total (height A h ω q)) δ⁻¹ := by
  have hd := P.regular.rich.pos
  have hs := (P.regular.at_height q).pos
  intro J I
  have hsub : P.sieve E q J ⊆ range (P.clock q J) := filter_subset _ _
  refine ⟨P.sieve E q J,(Nat.cast_le.mpr ((card_le_card hsub).trans_eq
    (card_range _))).trans (P.clock_high q J),fun v hv ↦
      (Nat.cast_le.mpr (P.in_sieve hv).le).trans (P.clock_high _ _),?_⟩
  intro t
  have he : Sampling.poly (P.sieve E q J) (fun _ ↦ 1) t =
      (P.clock q J:ℂ) * P.matrixRow E t q J I := by
    simpa only [Sampling.poly,one_mul,Nat.cast_one,div_one] using P.matrix_entry E q t J I
  rw [he,norm_mul,Complex.norm_natCast,div_eq_mul_inv,← mul_inv,le_inv_mul_iff₀ (mul_pos hd hs)]
  exact mul_le_mul_of_nonneg_right (P.clock_below _ _) (norm_nonneg _)

end PMix.Reversal.Chain
