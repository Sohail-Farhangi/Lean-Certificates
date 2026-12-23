module
public import Witness.Flat
/-! Exact independence of the new column index and all old tests. -/
@[expose] public section
noncomputable section
namespace Witness.Clock
open MeasureTheory Filter Finset
variable {X : Type*} [MeasurableSpace X] (C : Clock X)

def weight (j : ℕ) (I : Finset ℕ) := (I.card : ℝ) / C.radix j

def col (j : ℕ) (I : Finset ℕ) : Set (X × ZMod 2) := {p | C.digit j p.1 ∈ I}

theorem col_meas (j : ℕ) (I : Finset ℕ) : MeasurableSet (C.col j I) :=
  ((C.digit_meas j).comp measurable_fst) (Set.Finite.measurableSet (finite_toSet I))

theorem weight_range {j : ℕ} {I : Finset ℕ} (hi : I ⊆ range (C.radix j)) :
    C.weight j I ∈ Set.Icc (0 : ℝ) 1 := by
  unfold weight
  refine ⟨by positivity,(div_le_one (Nat.cast_pos.mpr (C.radix_pos j))).mpr ?_⟩
  exact Nat.cast_le.mpr ((card_le_card hi).trans_eq (card_range _))

theorem digit_joint (j : ℕ) {I : Finset ℕ} (hi : I ⊆ range (C.radix j)) (A : Set ℕ) :
    C.R.measure.real ((C.digit j ⁻¹' (I : Set ℕ)) ∩ (C.read j ⁻¹' A)) =
      C.weight j I * C.R.measure.real (C.read j ⁻¹' A) := by
  classical
  let D := (range (C.P j)).filter (· ∈ A)
  have hd : D ⊆ range (C.P j) := filter_subset _ _
  have he : C.read j ⁻¹' A = C.read j ⁻¹' (D : Set ℕ) := by
    ext x; simp [D,C.bound j x]

  let G := grid (C.P j) I D
  have hG : G ⊆ range (C.P (j+1)) := by
    intro a ha
    obtain ⟨⟨i,k⟩,hik,rfl⟩ := mem_image.mp ha
    exact mem_range.mpr ((grid_bound (mem_range.mp (hi (mem_product.mp hik).1))
      (mem_range.mp (hd (mem_product.mp hik).2))).trans_eq (C.factor j))
  have he' : (C.digit j ⁻¹' (I : Set ℕ)) ∩ (C.read j ⁻¹' (D : Set ℕ)) =
      C.read (j+1) ⁻¹' (G : Set ℕ) := by
    ext x
    constructor
    · rintro ⟨h1,h2⟩
      exact mem_image.mpr ⟨(C.digit j x,C.read j x),mem_product.mpr ⟨h1,h2⟩,
        (C.split j x).symm⟩
    · intro hx
      obtain ⟨⟨i,k⟩,hik,h⟩ := mem_image.mp hx
      have hk := mem_range.mp (hd (mem_product.mp hik).2)
      change C.P j*i+k = C.read (j+1) x at h
      change C.digit j x ∈ I ∧ C.read j x ∈ D
      rw [digit,← C.compatible (Nat.le_succ j) x,← h,Nat.mul_add_mod,Nat.mod_eq_of_lt hk,
        Nat.mul_add_div (C.positive j),Nat.div_eq_of_lt hk,Nat.add_zero]
      exact mem_product.mp hik
  rw [he,he',C.mass _ _ hG,C.mass _ _ hd,weight,← C.factor j,Nat.cast_mul]
  unfold G
  rw [grid_card hd,Nat.cast_mul]
  ring
end Witness.Clock
