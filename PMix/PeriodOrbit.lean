module

public import PMix.TileOffset

/-! # The horizontal potential of a vertical offset -/
@[expose] public section
noncomputable section
namespace PMix.Sectors
open Set MeasureTheory

namespace Period
variable {ι : Type*} [Fintype ι]

def coord (r : ι → ℝ) : (ι → ℤ) →+ ℝ where
  toFun c := ∑ i, c i • r i
  map_zero' := by simp
  map_add' := by simp [add_smul,Finset.sum_add_distrib]

variable (r : ι → ℝ)

theorem single [DecidableEq ι] (i : ι) : coord r (Pi.single i 1) = r i := by
  change (∑ j, (Pi.single i 1 : ι → ℤ) j • r j) = _
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  simp

def orbit (y : ℝ) := {x | ∃ c, y - x = coord r c}

theorem orbit_nonempty (y : ℝ) : (orbit r y).Nonempty :=
  ⟨y,0,by simp⟩

theorem orbit_same {y z : ℝ} {c : ι → ℤ} (h : z - y = coord r c) :
    orbit r z = orbit r y := by
  ext x
  constructor
  · rintro ⟨d,hd⟩
    exact ⟨d-c,by rw [map_sub,← hd,← h]; ring⟩
  rintro ⟨d,hd⟩
  exact ⟨d+c,by rw [map_add,← hd,← h]; ring⟩

end Period
end PMix.Sectors
