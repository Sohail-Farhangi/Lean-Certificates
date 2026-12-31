module

public import PMix.OffsetScale

/-! # Multiplicities at the intermediate level -/

@[expose] public section
noncomputable section
namespace PMix.Offset

variable {P : Constants}

/-- Every entry of the outermost positive factor lies in [1,M].
The remaining column may be a single unit vector. -/
theorem column_bounds {ι : Type*} [Fintype ι] {A : Fin P.d → ι → ℝ} {v : ι → ℝ}
    (hA : ∀ i j, 1 ≤ A i j) (hM : ∀ i j, A i j ≤ P.M) (hv : ∀ j, 0 ≤ v j) :
    (∀ i, 0 ≤ ∑ j, A i j * v j) ∧
    ∀ i k, (∑ j, A k j * v j) ≤ P.M * ∑ j, A i j * v j := by
  constructor
  · intro i
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (zero_le_one.trans (hA i j)) (hv j)
  intro i k
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  exact (mul_le_mul_of_nonneg_right (hM k j) (hv j)).trans
    (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (hv j) (hA i j)) P.matrix.le)

/-- The expanded height relation and bounds in a single intermediate chart. -/
structure Column (P : Constants) (S r : ℝ) where
  N : Fin P.d → ℝ
  height : Fin P.d → ℝ
  width : Fin P.d → ℝ
  nonneg : ∀ i, 0 ≤ N i
  ratio : ∀ i k, N k ≤ P.M * N i
  height_low : ∀ i, P.lo ≤ height i
  height_high : ∀ i, height i ≤ P.hi
  width_pos : ∀ i, 0 < width i
  normalized : ∑ i, width i = 1
  expand : S * r = ∑ i, N i * height i

namespace Column
variable {S r : ℝ} (C : Column P S r)

theorem width_le (i : Fin P.d) : C.width i ≤ 1 :=
  (Finset.single_le_sum (s := Finset.univ) (f := C.width)
    (fun j _ ↦ (C.width_pos j).le) (Finset.mem_univ i)).trans_eq C.normalized

theorem multiplicity (hs : 0 < S) (hr : P.lo ≤ r) (i : Fin P.d) :
    P.c ≤ C.N i / S := by
  have hsum : S * P.lo ≤ ∑ _k : Fin P.d, (P.M * C.N i) * P.hi := by
    apply (mul_le_mul_of_nonneg_left hr hs.le).trans
    rw [C.expand]
    exact Finset.sum_le_sum fun k _ ↦ mul_le_mul (C.ratio i k) (C.height_high k)
      (P.low.le.trans (C.height_low k)) (mul_nonneg P.matrix.le (C.nonneg i))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hpos := mul_pos (mul_pos (show (0:ℝ) < P.d from Nat.cast_pos.mpr P.dim) P.matrix) P.high
  rw [Constants.c, div_le_div_iff₀ hpos hs]
  linarith only [hsum]

theorem weighted_sum (hs : 0 < S) (hr : P.lo ≤ r)
    (f : Fin P.d → ℝ) (hf : ∀ i, 0 ≤ f i) :
    P.c * (∑ i, C.width i * f i) ≤ ∑ i, (C.N i / S) * f i := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right P.c_pos.le
    (C.width_le i)).trans (C.multiplicity hs hr i)) (hf i)

end Column
end PMix.Offset
