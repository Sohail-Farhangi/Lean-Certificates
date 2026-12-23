module
public import Witness.Dynamics
public import Witness.Repeat
/-! Coordinates of the prescribed inverse limit. -/
@[expose] public section
noncomputable section
namespace Witness
open MeasureTheory Filter Finset

/-- No normalization of the first period or bound on subsequent
ratios is imposed. The last field says the finite coordinates generate
the Borel sigma algebra. -/
structure Clock (X : Type*) [m : MeasurableSpace X] where
  R : Dyn X
  P : ℕ → ℕ
  positive : ∀ j, 0 < P j
  grows : Tendsto P atTop atTop
  divides : ∀ {i j}, i ≤ j → P i ∣ P j
  read : ℕ → X → ℕ
  measurable : ∀ j, Measurable (read j)
  bound : ∀ j x, read j x < P j
  compatible : ∀ {i j}, i ≤ j → ∀ x, read j x % P i = read i x
  rotates : ∀ j x, read j (R.act step x) = (read j x + 1) % P j
  generates : m = MeasurableSpace.generateFrom
    {A | ∃ j, ∃ B : Set ℕ, A = read j ⁻¹' B}

variable {X : Type*} [MeasurableSpace X]

theorem read_measure {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → ℕ} (hf : Measurable f) (B : Finset ℕ) (a : ℝ)
    (ha : ∀ i ∈ B, μ.real {x | f x = i} = a) :
    μ.real (f ⁻¹' (B : Set ℕ)) = B.card * a := by
  have h : f ⁻¹' (B : Set ℕ) = ⋃ i ∈ B, {x | f x = i} := by
    ext; simp
  rw [h,measureReal_biUnion_finset]
  · rw [sum_congr rfl ha,sum_const,nsmul_eq_mul]
  · intro i _ j _ hne
    exact Set.disjoint_left.mpr fun x hi hj => hne (Eq.trans (Eq.symm hi) hj)
  · exact fun _ _ => measurableSet_eq_fun hf measurable_const

namespace Clock
variable (C : Clock X)
theorem rotate (j n : ℕ) (x : X) :
    C.read j (advance C.R n x) = (C.read j x + n) % C.P j := by
  induction n with
  | zero => rw [advance_zero,id_eq,Nat.add_zero,Nat.mod_eq_of_lt (C.bound j x)]
  | succ n ih =>
    rw [advance_succ,C.rotates,ih,Nat.mod_add_mod,Nat.add_assoc]

theorem multiple {j n : ℕ} (h : C.P j ∣ n) (x : X) :
    C.read j (advance C.R n x) = C.read j x := by
  obtain ⟨k,rfl⟩ := h
  rw [C.rotate,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (C.bound j x)]

theorem equal_mass (j i : ℕ) (hi : i < C.P j) :
    C.R.measure.real {x | C.read j x = i} = C.R.measure.real {x | C.read j x = 0} := by
  have hm := measurableSet_eq_fun (C.measurable j) (measurable_const (a := i))
  rw [← (C.R.preserves (atTime i)).measureReal_preimage hm.nullMeasurableSet]
  congr 1
  ext x
  change C.read j (advance C.R i x) = i ↔ C.read j x = 0
  rw [C.rotate]
  have hx := C.bound j x
  by_cases h : C.read j x + i < C.P j
  · rw [Nat.mod_eq_of_lt h]; omega
  · rw [Nat.mod_eq_sub_mod (by omega : C.P j ≤ C.read j x + i),
      Nat.mod_eq_of_lt (by omega : C.read j x + i - C.P j < C.P j)]
    omega

theorem mass (j : ℕ) (B : Finset ℕ) (hB : B ⊆ range (C.P j)) :
    C.R.measure.real (C.read j ⁻¹' (B : Set ℕ)) = B.card / (C.P j : ℝ) := by
  have h := read_measure (C.measurable j) (range (C.P j)) _
    (fun i hi => C.equal_mass j i (mem_range.mp hi))
  have hu : C.read j ⁻¹' (range (C.P j) : Set ℕ) = Set.univ := by
    ext x; simp [C.bound j x]
  rw [hu,probReal_univ,card_range] at h
  rw [read_measure (C.measurable j) B _ (fun i hi => C.equal_mass j i (mem_range.mp (hB hi)))]
  apply (eq_div_iff (Nat.cast_ne_zero.mpr (C.positive j).ne')).mpr
  rw [mul_assoc,mul_comm _ (C.P j : ℝ),← h,mul_one]

end Clock
end Witness
