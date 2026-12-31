module

public import PCoeff.TwinGauge
public import PCoeff.TwinRear

/-! # The compact-height box lies in the region of the twin event -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Dock
open PMix.Rauzy Return PMix.Marker Suspend Radial Matrix
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {A J l v t b : List (Arrow (Fin k))} {x y z : Space k}
  {g : Gaps r A J} {F G : Set (Space k × Space k)}

open Sector
variable {a : Space k × Space k} {P : Space k × Space k → ℝ}

open PMix.Fixed.Clock Traverse.Twins
variable {u d b' : ℝ} {i j o : Fin k}


theorem box_inside (p : Rows (Fin k))
    (hu : u ∈ Ioo (0:ℝ) 1) (hd : 0 < d) :
    box i j u ×ˢ middle p d ⊆ region p (twins p i j d u) (readWidth i) := by
  rintro ⟨x,z⟩ ⟨hx,hz⟩
  obtain ⟨hx₀,hx₂,hi,hx'⟩ := box_props hu hx
  obtain ⟨hz,⟨ht,ht'⟩,ha⟩ := hz
  have hh (o) : 0 < height p z o := (mul_pos hd ht).trans (ha o)
  refine ⟨⟨hx₀,hz⟩,⟨⟨fun o ↦ (ha o).le,hx'⟩,?_,?_⟩,hi⟩
  · exact Finset.sum_pos (s:=Finset.univ) (fun o _ ↦ mul_pos (hh o) (hx₀ o))
      ⟨i,Finset.mem_univ _⟩
  have he : height p z ⬝ᵥ x ≤ total p z * 2 := by
    rw [total_eq,Finset.sum_mul]
    exact Finset.sum_le_sum fun o _ ↦ mul_le_mul_of_nonneg_left (hx₂ o) (hh o).le
  exact he.trans (by linarith only [ht'])

end Dock
end PMix.Fixed
