module

public import NilBohr.CircleKernel

/-!
# Characters on successive polynomial subgroups

The coordinates are the Newton coefficients (forward differences at zero),
read modulo one. Once all smaller superdiagonals are integer-valued, a
coordinate on the next superdiagonal is additive modulo one. If the next
higher difference of that entry also vanishes modulo one, the character is
fixed by translation of the time variable. Binomial polynomials give a
continuous real lift which changes just one coordinate.
-/

@[expose] public section
noncomputable section
namespace NilBohr.PolyGroup

open Polynomial WeightedMatrices PolynomialRounding
open Finset
variable {n V : ℕ} {a : Fin n → ℕ} {h : Monotone a}

abbrev Index (n V : ℕ) := Fin n × Fin n × Fin (V+1)

def tests (a : Fin n → ℕ) (V : ℕ) : Finset (Index n V) :=
  univ.filter fun e => e.1 < e.2.1 ∧ e.2.2.val ≤ a e.2.1 - a e.1

def delta (f : ℝ → ℝ) (r : ℕ) : ℝ := ((fwdDiff (1 : ℝ))^[r]) f 0

theorem delta_add (f g : ℝ → ℝ) (r : ℕ) :
    delta (f + g) r = delta f r + delta g r := by
  simp only [delta, fwdDiff_iter_add, Pi.add_apply]

theorem delta_zero (f : ℝ → ℝ) (hzero : ∀ t, f t = 0) (r : ℕ) : delta f r = 0 := by
  simp [delta, fwdDiff_iter_eq_sum_shift, hzero]

def phase (A : G h) (i j : Fin n) (r : ℕ) : UnitAddCircle :=
  (delta (fun t => val A t i j) r : UnitAddCircle)

def coord (e : Index n V) (A : G h) : UnitAddCircle :=
  phase A e.1 e.2.1 e.2.2

theorem circle_zero (x : ℝ) : (x : UnitAddCircle) = 0 ↔ IsIntegralReal x := by
  simp only [AddCircle.coe_eq_zero_iff, IsIntegralReal, zsmul_eq_mul, mul_one]

theorem continuous_phase (i j : Fin n) (r : ℕ) :
    Continuous (fun A : G h => phase A i j r) := by
  apply (AddCircle.continuous_mk' (1 : ℝ)).comp
    (f := fun A : G h => delta (fun t => val A t i j) r)
  simp only [delta, fwdDiff_iter_eq_sum_shift]
  apply continuous_finsetSum
  intro k _
  rw [show (fun A : G h => ((-1 : ℤ) ^ (r - k) * r.choose k) •
    val A (0 + k • (1 : ℝ)) i j) = (fun A : G h =>
      (((-1 : ℤ) ^ (r-k) * r.choose k : ℤ) : ℝ) * val A (0 + k • (1 : ℝ)) i j)
      by simp only [zsmul_eq_mul]]
  exact continuous_const.mul ((continuous_val _).matrix_elem i j)

theorem phase_lattice (A : G h) (hA : IntegerValued A.mat) (i j : Fin n) (r : ℕ) :
    phase A i j r = 0 := by
  apply (circle_zero _).mpr
  apply fwdDiff_iter_integral_of_samples
  intro k _
  simpa only [zero_add, nsmul_eq_mul, mul_one, val, Int.cast_natCast] using hA (k : ℤ) i j

theorem phase_high (A : G h) (i j : Fin n) (r : ℕ) (hr : a j - a i < r) :
    phase A i j r = 0 := by
  change ((((fwdDiff (1 : ℝ))^[r]) (A.mat i j).eval 0 : ℝ) : UnitAddCircle) = 0
  rw [Polynomial.fwdDiff_iter_eq_zero_of_degree_lt ((A.bound i j).trans_lt hr)]
  rfl

theorem phase_shift (A : G h) (i j : Fin n) (r : ℕ) :
    phase (shift A) i j r = phase A i j (r+1) + phase A i j r := by
  let f : ℝ → ℝ := fun t => val A t i j
  have he : (fun t => val (shift A) t i j) = fun t => f (t+1) := by
    funext t
    change val (move 1 A) t i j = val A _ i j
    rw [val_move, add_comm]
  unfold phase delta
  rw [he, fwdDiff_iter_comp_add, ← AddCircle.coe_add, fwdDiff_iter_succ_apply, sub_add_cancel]

theorem integral_entry (A : G h) (i j : Fin n)
    (hz : ∀ r, r ≤ a j - a i → phase A i j r = 0) (z : ℤ) :
    IsIntegralReal (val A z i j) := by
  apply polynomial_integral_on_int_of_initial_samples _ _ (A.bound i j)
  intro l hl
  have he := shift_eq_sum_fwdDiff_iter (1 : ℝ) (A.mat i j).eval l 0
  simp only [zero_add, nsmul_eq_mul, mul_one] at he
  rw [he]
  apply IsIntegralReal.sum
  intro r hr
  have hint := (circle_zero _).mp (hz r (Nat.le_trans (Nat.le_of_lt_succ (mem_range.mp hr)) hl))
  exact (show IsIntegralReal ((l.choose r : ℕ) : ℝ) from
    ⟨(l.choose r : ℤ), by push_cast; rfl⟩).mul hint

/-- Isolate the two non-cross terms in one entry of a unitriangular product. -/
theorem cross_integral (A B : G h) {i j : Fin n} (hij : i < j)
    (ha : ∀ k, i < k → k < j → ∀ z : ℤ, IsIntegralReal (val A z i k))
    (hb : ∀ k, i < k → k < j → ∀ z : ℤ, IsIntegralReal (val B z k j)) (z : ℤ) :
    IsIntegralReal (val (A * B) z i j - (val A z i j + val B z i j)) := by
  let f (k : Fin n) := val A z i k * val B z k j
  have hi : i ∈ (univ : Finset (Fin n)) := mem_univ _
  have hj : j ∈ (univ : Finset (Fin n)).erase i := mem_erase.mpr ⟨hij.ne', mem_univ _⟩
  have he : val (A * B) z i j =
      ((∑ k ∈ (univ.erase i).erase j, f k) + val A z i j) + val B z i j := by
    rw [val_mul, Matrix.mul_apply]
    change (∑ k, f k) = _
    rw [← sum_erase_add _ f hi, ← sum_erase_add _ f hj]
    simp only [f, (unit_val A _).2 i, (unit_val B _).2 j, one_mul, mul_one]
  rw [he, add_assoc, add_sub_cancel_right]
  apply IsIntegralReal.sum
  intro k hk
  obtain ⟨hkj,hk'⟩ := mem_erase.mp hk
  have hki := (mem_erase.mp hk').1
  rcases lt_or_gt_of_ne hki with hki | hik
  · rw [show f k = 0 by simp [f, (unit_val A _).1 i k hki]]
    exact IsIntegralReal.zero
  rcases lt_or_gt_of_ne hkj with hkj | hjk
  · exact (ha k hik hkj z).mul (hb k hik hkj z)
  rw [show f k = 0 by simp [f, (unit_val B _).1 k j hjk]]
  exact IsIntegralReal.zero

theorem phase_mul (A B : G h) {i j : Fin n} (hij : i < j)
    (ha : ∀ k, i < k → k < j → ∀ z : ℤ, IsIntegralReal (val A z i k))
    (hb : ∀ k, i < k → k < j → ∀ z : ℤ, IsIntegralReal (val B z k j)) (r : ℕ) :
    phase (A * B) i j r = phase A i j r + phase B i j r := by
  let f := fun t => val A t i j
  let g := fun t => val B t i j
  let e := fun t => val (A * B) t i j - (f t + g t)
  have he : (fun t => val (A * B) t i j) = e + (f + g) := by
    funext t
    simp [e]
  have he0 : (delta e r : UnitAddCircle) = 0 := by
    apply (circle_zero _).mpr
    apply fwdDiff_iter_integral_of_samples
    intro k _
    simpa only [e, f, g, zero_add, nsmul_eq_mul, mul_one, Int.cast_natCast] using
      cross_integral A B hij ha hb (k : ℤ)
  unfold phase
  rw [he, delta_add, delta_add, AddCircle.coe_add, he0, zero_add]
  rfl

end NilBohr.PolyGroup
