module

public import PMix.ZipTable

/-! # The surviving subintervals in a single move -/
@[expose] public section
noncomputable section
namespace PMix.Zip
open PMix.Rauzy PMix.Sectors Set
open scoped Matrix

variable {α X : Type*} [DecidableEq α] {H : Motion X} {P : ℝ → ℝ → X} {d : ℝ}
    {p q : Rows α} {x y a b : α → ℝ} {e : Arrow α}

variable {w l : α} {U V W Z : α → ℝ}

namespace Table
omit [DecidableEq α]
variable (T : Table w l U V W Z x y)
include T

theorem subset (hx : 0 < x l) (i : α) : Ico 0 (y i) ⊆ Ico 0 (x i) := by
  by_cases hi : i = w
  · subst i
    exact Ico_subset_Ico le_rfl (by linarith [T.len])
  rw [T.other _ hi]

theorem part (hy : 0 < y w) (hne : w ≠ l) {u : ℝ} (hu : u ∈ Ico 0 (y l)) :
    y w + u ∈ Ico 0 (x w) := by
  rw [T.other l hne.symm] at hu
  exact ⟨add_nonneg hy.le hu.1,by linarith [T.len,hu.2]⟩

theorem edge (hx : 0 < x l) (hy : d ≤ y w) {u : ℝ} (hu : u ∈ Ioc 0 d) :
    y w ∈ Ico 0 (x w) ∧ y w + -u ∈ Ico 0 (x w) := by
  have := T.len
  exact ⟨⟨by linarith [hu.1,hu.2],by linarith⟩,
    ⟨by linarith [hu.2],by linarith [hu.1]⟩⟩

end Table
end PMix.Zip
