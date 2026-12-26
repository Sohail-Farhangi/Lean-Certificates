module

public import IET.LocalLevel
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Uniform bounds for the original-clock averaging operator

We multiply the sum by the chart width rather than the reciprocal of
the number of summands. This just multiplies the paper's operator by
the positive scalar q times a. It avoids all division and gives the
same non-vanishing and transport statements.
-/

@[expose] public section
noncomputable section

namespace IET.Local

open Filter MeasureTheory Set
open scoped InnerProductSpace ENNReal Function ComplexConjugate

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ω : Measure Y}

/-- The first q levels over the good part of a normalized base. -/
structure Tower (μ : Measure X) (ω : Measure Y) where
  q : ℕ
  a : ℝ
  pos : 0 < a
  good : Set Y
  view : Fin q → Y → X
  level : Fin q → Set X
  piece : ∀ l, Piece μ ω a good (view l) (level l)
  disjoint : Pairwise (Disjoint on level)

/-- A smaller reference branch. -/
structure Reference (t : Tower μ ω) where
  base : Set Y
  meas : MeasurableSet base
  sub : base ⊆ t.good
  part : Fin t.q → Set X
  piece : ∀ l, Piece μ ω t.a base (t.view l) (part l)
  disjoint : Pairwise (Disjoint on part)

namespace Tower

def raw (t : Tower μ ω) (w : Fin t.q → ℂ) : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 ω :=
  (t.a : ℂ) • ∑ l, conj (w l) • (t.piece l).pull

theorem raw_apply (t : Tower μ ω) (w : Fin t.q → ℂ) (F : Lp ℂ 2 μ) :
    t.raw w F = (t.a : ℂ) • ∑ l, conj (w l) • (t.piece l).pull F := by
  simp [raw, LinearMap.sum_apply]

theorem raw_bound (t : Tower μ ω) (w : Fin t.q → ℂ) (F : Lp ℂ 2 μ) :
    ‖t.raw w F‖ ^ 2 ≤ (t.a * ∑ l, ‖w l‖ ^ 2) * ‖F‖ ^ 2 := by
  let b (l : Fin t.q) := ‖(t.piece l).pull F‖
  have h : ‖t.raw w F‖ ≤ t.a * ∑ l, ‖w l‖ * b l := by
    rw [raw_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg t.pos.le]
    apply mul_le_mul_of_nonneg_left _ t.pos.le
    refine (norm_sum_le _ _).trans ?_
    simp [norm_smul, b]
  calc
    _ ≤ (t.a * ∑ l, ‖w l‖ * b l) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ ≤ t.a ^ 2 * ((∑ l, ‖w l‖ ^ 2) * ∑ l, b l ^ 2) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (Finset.sum_mul_sq_le_sq_mul_sq _ _ _) (sq_nonneg _)
    _ = (t.a * ∑ l, ‖w l‖ ^ 2) * (t.a * ∑ l, b l ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Piece.energy_sum t.piece t.disjoint F)
      (mul_nonneg t.pos.le (Finset.sum_nonneg fun _ _ => sq_nonneg _))

def average (t : Tower μ ω) (w : Fin t.q → ℂ) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ω :=
  (t.raw w).mkContinuous (Real.sqrt (t.a * ∑ l, ‖w l‖ ^ 2)) fun F => by
    have h := Real.sqrt_le_sqrt (t.raw_bound w F)
    rw [Real.sqrt_mul (mul_nonneg t.pos.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)),
      Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h
    exact h

theorem average_apply (t : Tower μ ω) (w : Fin t.q → ℂ) (F : Lp ℂ 2 μ) :
    t.average w F = (t.a : ℂ) • ∑ l, conj (w l) • (t.piece l).pull F := t.raw_apply w F

theorem average_bound (t : Tower μ ω) (w : Fin t.q → ℂ) {C M : ℝ}
    (hC : t.a * t.q ≤ C) (hw : ∀ l, ‖w l‖ ≤ M) :
    ‖t.average w‖ ≤ Real.sqrt (C * M ^ 2) := by
  have hb : t.a * ∑ l, ‖w l‖ ^ 2 ≤ C * M ^ 2 := by
    calc
      _ ≤ t.a * ∑ _l : Fin t.q, M ^ 2 := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun l _ => pow_le_pow_left₀ (norm_nonneg _) (hw l) 2) t.pos.le
      _ = t.a * t.q * M ^ 2 := by simp [mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right hC (sq_nonneg _)
  refine (t.average w).opNorm_le_bound (Real.sqrt_nonneg _) (fun F => ?_)
  have h := Real.sqrt_le_sqrt ((t.raw_bound w F).trans <|
    mul_le_mul_of_nonneg_right hb (sq_nonneg _))
  have hC' := (mul_nonneg t.pos.le (Nat.cast_nonneg (α := ℝ) t.q)).trans hC
  rw [Real.sqrt_mul (mul_nonneg hC' (sq_nonneg _)), Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (norm_nonneg _)] at h
  exact h

end Tower

namespace Reference

variable {t : Tower μ ω}

def block (r : Reference t) : Set X := ⋃ l, r.part l

theorem measurable (r : Reference t) : MeasurableSet r.block :=
  MeasurableSet.iUnion fun l => (r.piece l).dst

variable [IsFiniteMeasure μ]

def profile (r : Reference t) (w : Fin t.q → ℂ) : Lp ℂ 2 μ :=
  ∑ l, w l • flag μ (r.piece l).dst

/-- The test against the reference branch is exactly the test against
the corresponding piecewise constant profile in the original space. -/
theorem pair [IsFiniteMeasure ω] (r : Reference t) (w : Fin t.q → ℂ) (F : Lp ℂ 2 μ) :
    ⟪flag ω r.meas, t.average w F⟫_ℂ = ⟪r.profile w, F⟫_ℂ := by
  rw [Tower.average_apply, inner_smul_right, inner_sum, Finset.mul_sum, profile, sum_inner]
  apply Finset.sum_congr rfl
  intro l _
  rw [inner_smul_right, inner_smul_left, mul_left_comm]
  exact congrArg (fun z => conj (w l) * z) ((t.piece l).pair (r.piece l) r.sub F)

theorem profile_ae (r : Reference t) (w : Fin t.q → ℂ) :
    ∀ᵐ x ∂μ, (∀ l, x ∈ r.part l → r.profile w x = w l) ∧
      (x ∉ r.block → r.profile w x = 0) := by
  have he (l : Fin t.q) : ∀ᵐ x ∂μ,
      (w l • flag μ (r.piece l).dst : Lp ℂ 2 μ) x =
      w l * (r.part l).indicator (fun _ => (1 : ℂ)) x := by
    filter_upwards [Lp.coeFn_smul (w l) (flag μ (r.piece l).dst), flag_ae (μ := μ) (r.piece l).dst]
      with x h₁ h₂
    rw [h₁, Pi.smul_apply, h₂, smul_eq_mul]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun l => w l • flag μ (r.piece l).dst),
    ae_all_iff.mpr he] with x hx hw
  unfold profile
  rw [hx, Finset.sum_apply]
  simp_rw [hw]
  constructor
  · intro l hl
    rw [Finset.sum_eq_single l]
    · simp [hl]
    · intro j _ hj
      have h : x ∉ r.part j := fun h' => Set.disjoint_left.mp (r.disjoint hj) h' hl
      simp [h]
    · simp
  · intro h
    apply Finset.sum_eq_zero
    intro j _
    have h' : x ∉ r.part j := fun hx => h (mem_iUnion.mpr ⟨j, hx⟩)
    simp [h']

end Reference

end IET.Local

end
