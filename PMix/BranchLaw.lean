module

public import PMix.VolumeCoding

/-! # The normalized volume dictionary and the cost of one branch (§4)

Free draws use the selected first-level volumes, divided by their sum Z.
Restricting to the dictionary costs at most a factor two. At a prescribed
position the periodic letter has probability one and every other letter
has probability zero. Its first-level volume lower bound pays for this
change of law; the child distortion is still charged only once.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Metric
open scoped Classical ENNReal
namespace PMix.Tree

variable {A X : Type*} [Fintype A] [MetricSpace X] [MeasurableSpace X]
  {S : Branches A X} {V : Measure X}

def Branches.Z (S : Branches A X) (V : Measure X) : ℝ :=
  ∑ i : A, V.real (S.U [i])

/-- Geometry and normalization of a single finite dictionary. -/
structure BranchLaw (S : Branches A X) (V : Measure X) where
  period : A
  D : ℝ
  B : ℝ
  base : V.real S.base = 1
  pos : ∀ i : A, 0 < V.real (S.U [i])
  coverage : 1/2 ≤ S.Z V
  distortion : ∀ w : List A, ∀ i : A,
    V.real (S.U w) * V.real (S.U [i]) ≤ D * V.real (S.U (w ++ [i]))
  one_le : 1 ≤ D
  periodic : Real.exp (-B) ≤ V.real (S.U [period])
  cost : 0 ≤ B

namespace BranchLaw
variable (L : BranchLaw S V)

include L in
theorem root : 1 ≤ V.real (S.U []) := by rw [S.U_nil, L.base]

include L in
theorem Z_pos : 0 < S.Z V := lt_of_lt_of_le (by norm_num) L.coverage

def dictionary : Dictionary A where
  free i := V.real (S.U [i]) / S.Z V
  pos i := div_pos (L.pos i) L.Z_pos
  total := by rw [← Finset.sum_div]; exact div_self L.Z_pos.ne'
  period := L.period

@[simp] theorem period_eq : L.dictionary.period = L.period := rfl
theorem free_eq (i : A) : L.dictionary.free i = V.real (S.U [i]) / S.Z V := rfl

theorem free_le (i : A) : L.dictionary.free i ≤ 2 * V.real (S.U [i]) := by
  rw [L.free_eq, div_le_iff₀ L.Z_pos]
  linarith only [mul_le_mul_of_nonneg_left L.coverage (L.pos i).le]

theorem D_pos : 0 < L.D := one_pos.trans_le L.one_le

theorem log_nonneg : 0 ≤ Real.log (2 * L.D) := Real.log_nonneg (by linarith only [L.one_le])

/-- The uniform step bound works for any itinerary of forced positions. -/
theorem step (f : ℕ → Prop) (w : List A) (i : A) :
    V.real (S.U w) * L.dictionary.step f w.length i ≤
      Real.exp (Real.log (2*L.D) + if f w.length then L.B else 0) *
        V.real (S.U (w ++ [i])) := by
  have hD := mul_pos (show (0:ℝ) < 2 by norm_num) L.D_pos
  rw [Dictionary.step, L.period_eq]
  by_cases hf : f w.length
  · rw [ite_eq_left hf, ite_eq_left hf, Real.exp_add, Real.exp_log hD]
    by_cases hi : i = L.period
    · subst i
      rw [ite_eq_left rfl, mul_one]
      have h := (mul_le_mul_of_nonneg_left L.periodic
        (show 0 ≤ V.real (S.U w) from ENNReal.toReal_nonneg)).trans (L.distortion w L.period)
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at h
      have hp := mul_nonneg (mul_nonneg L.D_pos.le (Real.exp_pos L.B).le)
        (show 0 ≤ V.real (S.U (w ++ [L.period])) from ENNReal.toReal_nonneg)
      linarith only [h,hp]
    rw [ite_eq_right hi, mul_zero]
    exact mul_nonneg (mul_pos hD (Real.exp_pos _)).le ENNReal.toReal_nonneg
  rw [ite_eq_right hf, ite_eq_right hf, add_zero, Real.exp_log hD]
  exact (mul_le_mul_of_nonneg_left (L.free_le i)
    (show 0 ≤ V.real (S.U w) from ENNReal.toReal_nonneg)).trans
      (by linarith only [L.distortion w i])

variable {δ ξ : ℝ} {C₀ : ℕ} {P : ℕ → ℕ} {R : Set (ℕ × ℕ)}

theorem prefix_bound (h : Schedule.Sparse δ C₀ P R) (ξ : ℝ) (w : List A) :
    ENNReal.ofReal (Real.exp ξ ^ w.length *
      L.dictionary.mass (Schedule.forced Schedule.dyadic P R) w) ≤
    ENNReal.ofReal (Real.exp ((ξ + Real.log (2*L.D) + L.B*δ) * w.length)) * V (S.U w) :=
  L.dictionary.volume_prefix_bound S V h L.cost L.root (L.step _) ξ w

theorem rate_nonneg (h : Schedule.Sparse δ C₀ P R) (hξ : 0 ≤ ξ) :
    0 ≤ ξ + Real.log (2*L.D) + L.B*δ := by
  have hδ : 0 ≤ δ := by
    have hh := h.initial 1
    simp only [Nat.cast_one,mul_one] at hh
    exact (Nat.cast_nonneg _).trans hh
  exact add_nonneg (add_nonneg hξ L.log_nonneg) (mul_nonneg L.cost hδ)

variable [MeasurableSpace A] [MeasurableSingletonClass A] [BorelSpace X]
  {Cvol r₀ M a d : ℝ}

def markedCoding (h : Schedule.Sparse δ C₀ P R) (bad : ℕ → List A → Prop)
    (hξ : 0 ≤ ξ) (hs : IsSigmaCompact S.base) (hM : 0 < M) (ha : 0 < a)
    (hd : S.Shrinks M a) (hC : 0 < Cvol) (hr₀ : 0 < r₀)
    (hvol : ∀ x : X, ∀ r : ℝ, 0 < r → r < r₀ →
      V (ball x r) ≤ ENNReal.ofReal (Cvol * r ^ d)) :
    (L.dictionary.marked (Schedule.forced Schedule.dyadic P R) bad).Coding (Real.exp ξ) d X :=
  L.dictionary.markedCoding S V h bad L.cost (L.rate_nonneg h hξ) L.root (L.step _)
    hs hM ha hd hC hr₀ hvol

theorem dimH_marked (h : Schedule.Sparse δ C₀ P R) (bad : ℕ → List A → Prop)
    (hξ : 0 ≤ ξ) (hs : IsSigmaCompact S.base) (hM : 0 < M) (ha : 0 < a)
    (hd : S.Shrinks M a) (hC : 0 < Cvol) (hr₀ : 0 < r₀)
    (hvol : ∀ x : X, ∀ r : ℝ, 0 < r → r < r₀ →
      V (ball x r) ≤ ENNReal.ofReal (Cvol * r ^ d))
    (hw : (L.dictionary.marked (Schedule.forced Schedule.dyadic P R) bad).Windows (Real.exp ξ)) :
    ENNReal.ofReal (d - (ξ + Real.log (2*L.D) + L.B*δ) / a) ≤
      dimH (S.code '' (L.dictionary.marked (Schedule.forced Schedule.dyadic P R) bad).survivors) :=
  L.dictionary.dimH_marked S V h bad L.cost (L.rate_nonneg h hξ) L.root (L.step _)
    hs hM ha hd hC hr₀ hvol hw

end BranchLaw
end PMix.Tree
