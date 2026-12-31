module

public import PMix.CodeLimit
public import PMix.Prescribed

/-!
# From one-step volume distortion to the coding estimate (§§4, 6)

Apply the sparse prefix estimate to the actual volumes of the geometric
cylinders. The inflation of the surviving law contributes ξ per letter,
the ordinary distortion contributes C, and the extra charge for prescribed
letters contributes at most Bδ. There is no additional multiplicative loss.
-/

@[expose] public section
noncomputable section

open Set Metric MeasureTheory
open scoped ENNReal Classical

namespace PMix.Tree.Dictionary

variable {A X : Type*} [Fintype A] [MetricSpace X] [MeasurableSpace X]
    (D : Dictionary A) (S : Branches A X) (V : Measure X)
    {δ : ℝ} {C₀ : ℕ} {P : ℕ → ℕ} {R : Set (ℕ × ℕ)} {C B ξ : ℝ}

/-- The real-volume estimate implies the required extended-real mass
bound without a global finiteness assumption on the ambient measure. -/
theorem volume_prefix_bound (h : Schedule.Sparse δ C₀ P R) (hB : 0 ≤ B)
    (hroot : 1 ≤ V.real (S.U []))
    (hstep : ∀ w : List A, ∀ i : A, V.real (S.U w) *
        D.step (Schedule.forced Schedule.dyadic P R) w.length i ≤
      Real.exp (C + if Schedule.forced Schedule.dyadic P R w.length then B else 0) *
        V.real (S.U (w ++ [i])))
    (ξ : ℝ) (w : List A) :
    ENNReal.ofReal (Real.exp ξ ^ w.length * D.mass (Schedule.forced Schedule.dyadic P R) w) ≤
      ENNReal.ofReal (Real.exp ((ξ+C+B*δ) * w.length)) * V (S.U w) := by
  have hm := D.prefix_bound h (fun u ↦ V.real (S.U u)) C B ξ hB hroot
    (fun _ ↦ ENNReal.toReal_nonneg) hstep w
  refine (ENNReal.ofReal_le_ofReal hm).trans ?_
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact mul_le_mul_right ENNReal.ofReal_toReal_le _

variable [MeasurableSpace A] [MeasurableSingletonClass A] [BorelSpace X]
  {Cvol r₀ M a d : ℝ}

/-- Coding data for the law that also forbids impossible prefixes. -/
def markedCoding (h : Schedule.Sparse δ C₀ P R) (bad : ℕ → List A → Prop)
    (hB : 0 ≤ B) (hb : 0 ≤ ξ+C+B*δ)
    (hroot : 1 ≤ V.real (S.U []))
    (hstep : ∀ w : List A, ∀ i : A, V.real (S.U w) *
        D.step (Schedule.forced Schedule.dyadic P R) w.length i ≤
      Real.exp (C + if Schedule.forced Schedule.dyadic P R w.length then B else 0) *
        V.real (S.U (w ++ [i])))
    (hs : IsSigmaCompact S.base) (hM : 0 < M) (ha : 0 < a) (hd : S.Shrinks M a)
    (hC : 0 < Cvol) (hr₀ : 0 < r₀)
    (hvol : ∀ x : X, ∀ r : ℝ, 0 < r → r < r₀ →
      V (ball x r) ≤ ENNReal.ofReal (Cvol * r ^ d)) :
    (D.marked (Schedule.forced Schedule.dyadic P R) bad).Coding (Real.exp ξ) d X :=
  S.toCoding V hC hr₀ hM ha hb zero_lt_one hs hd hvol fun w _ ↦ by
    rw [one_mul]
    exact D.volume_prefix_bound S V h hB hroot hstep ξ w

/-- The resulting dimension estimate, once the conditional window bound is
known. This statement uses the original geometric map and real exponents. -/
theorem dimH_marked (h : Schedule.Sparse δ C₀ P R) (bad : ℕ → List A → Prop)
    (hB : 0 ≤ B) (hb : 0 ≤ ξ+C+B*δ)
    (hroot : 1 ≤ V.real (S.U []))
    (hstep : ∀ w : List A, ∀ i : A, V.real (S.U w) *
        D.step (Schedule.forced Schedule.dyadic P R) w.length i ≤
      Real.exp (C + if Schedule.forced Schedule.dyadic P R w.length then B else 0) *
        V.real (S.U (w ++ [i])))
    (hs : IsSigmaCompact S.base) (hM : 0 < M) (ha : 0 < a) (hd : S.Shrinks M a)
    (hC : 0 < Cvol) (hr₀ : 0 < r₀)
    (hvol : ∀ x : X, ∀ r : ℝ, 0 < r → r < r₀ →
      V (ball x r) ≤ ENNReal.ofReal (Cvol * r ^ d))
    (hw : (D.marked (Schedule.forced Schedule.dyadic P R) bad).Windows (Real.exp ξ)) :
    ENNReal.ofReal (d - (ξ+C+B*δ) / a) ≤
      dimH (S.code '' (D.marked (Schedule.forced Schedule.dyadic P R) bad).survivors) :=
  Avoidance.dimH_surviving hw
    (D.markedCoding S V h bad hB hb hroot hstep hs hM ha hd hC hr₀ hvol)

end PMix.Tree.Dictionary
