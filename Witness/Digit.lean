module
public import Witness.Clock
public import Witness.Budget
/-! Uniform mixed-radix digits, and no carry on a finite segment. -/
@[expose] public section
noncomputable section
namespace Witness.Clock
open MeasureTheory Filter Finset
variable {X : Type*} [MeasurableSpace X] (C : Clock X)

def radix (j : ℕ) : ℕ := C.P (j+1) / C.P j
theorem factor (j : ℕ) : C.P j * C.radix j = C.P (j+1) :=
  Nat.mul_div_cancel' (C.divides (Nat.le_succ j))

theorem radix_pos (j : ℕ) : 0 < C.radix j :=
  Nat.pos_of_ne_zero fun h => by
    have e := C.factor j
    rw [h,mul_zero] at e
    exact (C.positive (j+1)).ne e

def digit (j : ℕ) (x : X) : ℕ := C.read (j+1) x / C.P j
theorem digit_lt (j : ℕ) (x : X) : C.digit j x < C.radix j :=
  Nat.div_lt_of_lt_mul ((C.bound (j+1) x).trans_eq (C.factor j).symm)

theorem digit_meas (j : ℕ) : Measurable (C.digit j) :=
  (measurable_of_countable (fun a => a / C.P j)).comp (C.measurable (j+1))

theorem split (j : ℕ) (x : X) :
    C.read (j+1) x = C.P j * C.digit j x + C.read j x := by
  rw [← C.compatible (Nat.le_succ j) x]
  exact (Nat.div_add_mod _ _).symm

theorem digit_mass (j : ℕ) (B : Finset ℕ) (hb : B ⊆ range (C.radix j)) :
    C.R.measure.real (C.digit j ⁻¹' (B : Set ℕ)) = B.card / (C.radix j : ℝ) := by
  let A := grid (C.P j) B (range (C.P j))
  have hA : A ⊆ range (C.P (j+1)) := by
    intro i hi
    obtain ⟨⟨a,b⟩,hp,rfl⟩ := mem_image.mp hi
    obtain ⟨ha,hb'⟩ := mem_product.mp hp
    exact mem_range.mpr ((grid_bound (mem_range.mp (hb ha)) (mem_range.mp hb')).trans_eq
      (C.factor j))
  have eq : C.digit j ⁻¹' (B : Set ℕ) = C.read (j+1) ⁻¹' (A : Set ℕ) := by
    ext x
    constructor
    · intro h
      exact mem_image.mpr ⟨(C.digit j x,C.read j x),
        mem_product.mpr ⟨h,mem_range.mpr (C.bound j x)⟩,(C.split j x).symm⟩
    · intro h
      obtain ⟨⟨a,b⟩,hp,he⟩ := mem_image.mp h
      obtain ⟨ha,hb'⟩ := mem_product.mp hp
      change C.P j*a+b = C.read (j+1) x at he
      change C.read (j+1) x / C.P j ∈ B
      rw [← he,Nat.mul_add_div (C.positive j),Nat.div_eq_of_lt (mem_range.mp hb'),Nat.add_zero]
      exact ha
  rw [eq,C.mass _ _ hA]
  unfold A
  rw [grid_card (Finset.Subset.refl _),card_range,← C.factor j,Nat.cast_mul,Nat.cast_mul]
  have hp : (C.P j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (C.positive j).ne'
  have hr : (C.radix j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (C.radix_pos j).ne'
  field_simp

theorem no_carry {j k n : ℕ} {x : X} (h : C.read j x+n < C.P j) (hj : j ≤ k) :
    C.read k x+n < C.P k := by
  obtain ⟨q,hq⟩ := C.divides hj
  have hu := Nat.div_lt_of_lt_mul ((C.bound k x).trans_eq hq)
  rw [← C.compatible hj x] at h
  have ht := grid_bound hu h
  rw [← Nat.add_assoc,Nat.div_add_mod,← hq] at ht
  exact ht

theorem unchanged {j k n : ℕ} {x : X} (h : C.read j x+n < C.P j) (hj : j ≤ k) :
    C.digit k (advance C.R n x) = C.digit k x := by
  have hl := C.no_carry h hj
  have hu := C.no_carry h (hj.trans (Nat.le_succ k))
  rw [digit,C.rotate,Nat.mod_eq_of_lt hu,C.split k x,Nat.add_assoc,
      Nat.mul_add_div (C.positive k),Nat.div_eq_of_lt hl,Nat.add_zero]
end Witness.Clock
