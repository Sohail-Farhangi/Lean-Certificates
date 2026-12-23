module
public import Witness.Cocycle
public import Witness.Coin
/-! The exact flip on a good digit, with no exceptional points. -/
@[expose] public section
noncomputable section
namespace Witness.Clock
open MeasureTheory Filter Finset
variable {X : Type*} [MeasurableSpace X] (C : Clock X) (T : ℕ → Tile)

def Q : Dyn (X × ZMod 2) := skew coin C.R (C.chi_meas T)

theorem telescope {j n : ℕ} {x : X} (a : ZMod 2) (h : C.read j x+n < C.P j) :
    advance (C.Q T) n (x,a) =
    (advance C.R n x,C.label T j (advance C.R n x) - C.label T j x + a) := by
  induction n with
  | zero => simp [advance_zero]
  | succ n ih =>
    have hl : C.read j x+n < C.P j := by omega
    have hh : C.read j (advance C.R n x) + 1 < C.P j := by
      rw [C.rotate,Nat.mod_eq_of_lt hl]; omega
    rw [advance_succ,ih hl,Q,skew_step,advance_succ]
    simp only [C.chi_exact T hh,changeBit]
    congr 1
    abel

def good (j : ℕ) := C.digit j ⁻¹' ((T j).copies (C.radix j) : Set ℕ)

theorem good_meas (j : ℕ) : MeasurableSet (C.good T j) :=
  (C.digit_meas j) (Set.toFinite _).measurableSet

theorem good_mass {j : ℕ} {ε : ℝ} (ha : Accurate (T j) ε)
    (he : 0 < ε) (hr : ((T j).len : ℝ) < ε * C.radix j) :
    1-2*ε < C.R.measure.real (C.good T j) := by
  unfold good
  rw [C.digit_mass j _ (fun _ h => mem_range.mpr ((T j).copies_lt h))]
  exact (lt_div_iff₀ (Nat.cast_pos.mpr (C.radix_pos j))).mpr ((T j).copies_many ha he hr)

theorem fixed_label (j d : ℕ) (x : X) :
    C.label T j (advance C.R (C.P j*d) x) = C.label T j x := by
  apply sum_congr rfl
  intro i hi
  have e := C.multiple (j := i+1) (dvd_mul_of_dvd_left
    (C.divides (show i+1 ≤ j from mem_range.mp hi)) d) x
  simp only [word,digit,e]

theorem flip {j d : ℕ} {x : X} (hx : x ∈ C.good T j)
    (hd : d ∈ (T j).moves) (a : ZMod 2) :
    advance (C.Q T) (C.P j*d) (x,a) = (advance C.R (C.P j*d) x,1+a) := by
  obtain ⟨hlt,hb,_⟩ := (T j).copies_flip (i := C.digit j x) (r := C.radix j) hx hd
  have h : C.read (j+1) x + C.P j*d < C.P (j+1) := by
    have he := grid_bound hlt (C.bound j x)
    rw [C.split j x,add_right_comm,← Nat.mul_add,← C.factor j]
    exact he
  have hv : C.digit j (advance C.R (C.P j*d) x) = C.digit j x + d := by
    rw [digit,C.rotate,Nat.mod_eq_of_lt h,Nat.add_mul_div_left _ _ (C.positive j)]
    rfl
  rw [C.telescope T a h]
  have he : C.label T (j+1) (advance C.R (C.P j*d) x) = C.label T (j+1) x + 1 := by
    have hu := C.fixed_label T j d x
    unfold label at *
    rw [sum_range_succ,sum_range_succ,hu,word,hv,hb,word,add_assoc]
  rw [he,add_sub_cancel_left]
end Witness.Clock
