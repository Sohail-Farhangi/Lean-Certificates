module

public import NilBohr.NeighborhoodConsequences

/-!
# Checked bridges between the paper's notation and the formal definitions

These small statements make the distance convention, tie convention, and
neighborhood-intersection reading of recurrence directly inspectable.
-/

@[expose] public section
noncomputable section

namespace NilBohr.PaperDefinitions

theorem integerDistance_eq_paper_formula (x : ℝ) :
    integerDistance x = min (Int.fract x) (1 - Int.fract x) :=
  abs_sub_round_eq_min x

theorem integerDistance_le_distance_to_integer (x : ℝ) (z : ℤ) :
    integerDistance x ≤ |x - (z : ℝ)| := round_le x z

theorem integerDistance_le_half (x : ℝ) : integerDistance x ≤ 1 / 2 :=
  abs_sub_round x

theorem rounding_eq_paper_formula (x : ℝ) : round x = ⌊x + 1 / 2⌋ := round_eq x

theorem centered_residual_mem (x : ℝ) :
    x - (round x : ℝ) ∈ Set.Ico (-(1 / 2)) (1 / 2) := by
  have h := (round_eq_iff (x := x) (n := round x)).mp rfl
  constructor <;> linarith [h.1, h.2]

/-- Both ties go toward the larger integer, including the negative tie. -/
theorem half_integer_endpoints :
    round (1 / 2 : ℝ) = 1 ∧ round (-(1 / 2) : ℝ) = 0 := by
  constructor <;> rw [round_eq] <;> norm_num

theorem nilBohrRecurrent_iff_intersects_neighborhoods (S : Set ℕ) :
    NilBohrRecurrent S ↔
      ∀ m : ℕ, 0 < m → ∀ P : Fin m → SpecialGP, ∀ ε : ℝ, 0 < ε →
        (S ∩ specialNeighborhood P ε).Nonempty := by
  constructor
  · intro h m hm P ε hε
    obtain ⟨d, hd, hdS, hP⟩ := h m hm P ε hε
    exact ⟨d, hdS, hd, hP⟩
  · intro h m hm P ε hε
    obtain ⟨d, hdS, hd, hP⟩ := h m hm P ε hε
    exact ⟨d, hd, hdS, hP⟩

/-- The harmless unused value at zero has no effect on either recurrence
notion: common differences are strictly positive in both definitions. -/
theorem twoLarge_inter_positive_iff (S : Set ℕ) :
    TwoLarge (S ∩ {d | 0 < d}) ↔ TwoLarge S := by
  constructor
  · intro h k hk c
    obtain ⟨a, d, ha, hd, hdS, hmono⟩ := h k hk c
    exact ⟨a, d, ha, hd, hdS.1, hmono⟩
  · intro h k hk c
    obtain ⟨a, d, ha, hd, hdS, hmono⟩ := h k hk c
    exact ⟨a, d, ha, hd, ⟨hdS, hd⟩, hmono⟩

theorem nilBohrRecurrent_inter_positive_iff (S : Set ℕ) :
    NilBohrRecurrent (S ∩ {d | 0 < d}) ↔ NilBohrRecurrent S := by
  constructor
  · intro h m hm P ε hε
    obtain ⟨d, hd, hdS, hP⟩ := h m hm P ε hε
    exact ⟨d, hd, hdS.1, hP⟩
  · intro h m hm P ε hε
    obtain ⟨d, hd, hdS, hP⟩ := h m hm P ε hε
    exact ⟨d, hd, ⟨hdS, hd⟩, hP⟩

end NilBohr.PaperDefinitions
