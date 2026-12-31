module

public import PMix.PeriodOrbit

/-! # The horizontal potential of a vertical offset -/
@[expose] public section
noncomputable section
namespace PMix.Sectors
open Set MeasureTheory

namespace Period
variable {ι : Type*} [Fintype ι]

variable (r v : ι → ℝ)

open scoped Classical

def select (s : Set ℝ) : ℝ := if h : s.Nonempty then h.some else 0

theorem select_mem (y : ℝ) : select (orbit r y) ∈ orbit r y := by
  rw [select,dite_eq_left (orbit_nonempty r y)]
  exact (orbit_nonempty r y).some_mem

def index (y : ℝ) : ι → ℤ := Classical.choose (select_mem r y)

theorem index_coord (y : ℝ) :
    coord r (index r y) = y - select (orbit r y) :=
  (Classical.choose_spec (select_mem r y)).symm

def potential (y : ℝ) := coord v (index r y)

theorem potential_sub (hr : Function.Injective (coord r)) {y z : ℝ} {c : ι → ℤ}
    (h : z - y = coord r c) :
    potential r v z - potential r v y = coord v c := by
  have he : index r z - index r y = c := by
    apply hr
    rw [map_sub,index_coord,index_coord,orbit_same r h,← h]
    ring
  rw [potential,potential,← map_sub,he]

end Period
end PMix.Sectors
