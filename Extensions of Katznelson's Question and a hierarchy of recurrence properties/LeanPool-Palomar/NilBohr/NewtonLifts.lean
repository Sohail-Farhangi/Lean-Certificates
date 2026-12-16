module

public import NilBohr.NewtonCharacters

/-!
# Lifts for Newton coordinates

Real multiples of the binomial polynomial of order r change just the rth
Newton coordinate. Placing one such polynomial above the diagonal gives a
continuous lift for that coordinate in every intermediate quotient in which
the same coordinate has not yet been imposed.
-/

@[expose] public section
noncomputable section
namespace NilBohr.PolyGroup

open Polynomial WeightedMatrices PolynomialRounding Finset

variable {n V : ℕ} {a : Fin n → ℕ} {h : Monotone a}

def binom (r : ℕ) (x : ℝ) : ℝ[X] :=
  Polynomial.C (x / (r.factorial : ℝ)) * descPochhammer ℝ r

theorem binom_degree (r : ℕ) (x : ℝ) : (binom r x).natDegree ≤ r :=
  Polynomial.natDegree_mul_le.trans (by rw [natDegree_C, descPochhammer_natDegree, zero_add])

theorem binom_eval (r : ℕ) (x : ℝ) (l : ℕ) :
    (binom r x).eval (l : ℝ) = x * (l.choose r : ℝ) := by
  rw [binom, eval_mul, eval_C, Nat.cast_choose_eq_descPochhammer_div]
  ring

theorem delta_binom (r : ℕ) (x : ℝ) (k : ℕ) :
    delta (binom r x).eval k = if k = r then x else 0 := by
  rcases lt_trichotomy k r with h | rfl | h
  · rw [ite_eq_right h.ne, delta, fwdDiff_iter_eq_sum_shift]
    apply sum_eq_zero
    intro l hl
    have hlr := (Nat.le_of_lt_succ (mem_range.mp hl)).trans_lt h
    simp only [zero_add, nsmul_eq_mul, mul_one, binom_eval, Nat.choose_eq_zero_of_lt hlr,
      Nat.cast_zero, mul_zero, smul_zero]
  · rw [ite_eq_left rfl, delta, fwdDiff_iter_eq_partial_sum]
    rw [sum_eq_zero, zero_add, zero_add, binom_eval, Nat.choose_self, Nat.cast_one, mul_one]
    intro l hl
    rw [zero_add, binom_eval, Nat.choose_eq_zero_of_lt (mem_range.mp hl),
      Nat.cast_zero, mul_zero, smul_zero]
  · rw [ite_eq_right h.ne', delta,
      Polynomial.fwdDiff_iter_eq_zero_of_degree_lt ((binom_degree _ _).trans_lt h)]
    rfl

variable (h : Monotone a) (e : Index n V) (he : e ∈ tests a V)

include he in
def spike (x : ℝ) : G h where
  mat i j := if i = e.1 ∧ j = e.2.1 then binom e.2.2.val x else (1 : PolynomialReduction.PMat n) i j
  upper := by
    have hij := (mem_filter.mp he).2.1
    constructor
    · intro i j hji
      have hne : ¬ (i = e.1 ∧ j = e.2.1) := by
        rintro ⟨rfl,rfl⟩
        exact lt_asymm hij hji
      simp [hne, hji.ne']
    · intro i
      have hne : ¬ (i = e.1 ∧ i = e.2.1) := fun hv => hij.ne (hv.1.symm.trans hv.2)
      simp [hne]
  bound := by
    intro i j
    by_cases hpos : i = e.1 ∧ j = e.2.1
    · simp only [ite_eq_left hpos]
      rw [hpos.1,hpos.2]
      exact (binom_degree _ _).trans (mem_filter.mp he).2.2
    · simp only [ite_eq_right hpos]
      exact degreeBound_one a i j

theorem continuous_spike : Continuous (spike h e he) := by
  apply continuous_to_group
  intro t
  apply continuous_matrix
  intro i j
  by_cases hij : i = e.1 ∧ j = e.2.1
  · simp only [val, evalMat, spike, ite_eq_left hij, binom, eval_mul, eval_C]
    exact (continuous_id.div_const _).mul continuous_const
  · simp only [val, evalMat, spike, ite_eq_right hij]
    exact continuous_const

theorem coord_spike (x : ℝ) : coord e (spike h e he x) = (x : UnitAddCircle) := by
  unfold coord phase
  have he' : (fun t => val (spike h e he x) t e.1 e.2.1) =
      (binom e.2.2.val x).eval := by
    funext t
    simp [val, spike, evalMat]
  rw [he', delta_binom, ite_eq_left rfl]

theorem coord_spike_other (x : ℝ) (f : Index n V) (hf : f ∈ tests a V) (hne : f ≠ e) :
    coord f (spike h e he x) = 0 := by
  have hlt := (mem_filter.mp hf).2.1
  unfold coord phase
  by_cases hij : f.1 = e.1 ∧ f.2.1 = e.2.1
  · have hdeg : f.2.2.val ≠ e.2.2.val := fun ho =>
      hne (Prod.ext hij.1 (Prod.ext hij.2 (Fin.ext ho)))
    have he' : (fun t => val (spike h e he x) t f.1 f.2.1) =
        (binom e.2.2.val x).eval := by
      funext t
      simp only [val, spike, evalMat, ite_eq_left hij]
    rw [he', delta_binom, ite_eq_right hdeg]
    rfl
  · rw [delta_zero _ (fun t => by simp [val, evalMat, spike, hij, hlt.ne])]
    rfl

end NilBohr.PolyGroup
