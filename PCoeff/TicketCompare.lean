module

public import PCoeff.TicketRange
public import PCoeff.TapeCore

/-! # A single pair of constants works at every word length -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Return
open PMix.Rauzy Pressure Matrix Finset Real
open scoped Matrix
variable {k N n m : ℕ} {r p : Rows (Fin k)} {A J l v : List (Arrow (Fin k))}

variable (C : Cut r A J)

open Radial Radial.Upper PMix.SectionMap
variable {x y z : Space k}

open PMix.Tree PMix.Tree.Branches
variable {a δ c : ℝ}

variable (M : Margin r A J a)

open Suspend PMix.Marker
variable (hs : Standard r) (hc : Clean (A++J))

open Tape
variable {ξ ζ : Tape.Path (Gaps r A J)} {s t : ℤ}

open Sector
variable {U V : Set (Space k)}


include C M hs

theorem ticket_compare :
    ∃ D B : ℝ, 0 < D ∧ 0 < B ∧ ∀ n, ∀ w : Block r A J n,
      D * (gauge C M).wt k w ≤ ticket w ∧ ticket w ≤ B * (gauge C M).wt k w := by
  obtain ⟨δ,_,H,_⟩ := C.constants
  let K := ((Speed.length A)⁻¹ ^ k)⁻¹
  have hK : 0 < K := inv_pos.mpr (pow_pos (C.pos_inv A).1 _)
  have hd := ratio_positive C hs
  have hδ := H.positive
  refine ⟨sectionRatio r A J, K * (sectionRatio r A J * (1+δ⁻¹ ^ k)),
    hd,by positivity,fun n w ↦ ?_⟩
  have hw := ticket_range C hs w
  refine ⟨(mul_le_mul_of_nonneg_left (tile_lower C M w) hd.le).trans hw.1,hw.2.trans ?_⟩
  rw [mul_assoc K,mul_assoc (sectionRatio _ _ _)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (tile_upper C M H w) hd.le) hK.le

include hc in
omit M in
theorem sum_ticket (s : ℤ) (E : Set (Block r A J n)) :
    (tapeLaw r A J).real (event s E) = ∑' w : E, ticket w.val := by
  have := tape_one C hs hc
  rw [shift_blocks C hs hc s 0 E,event_sum]
  exact tsum_congr fun w ↦ ticket_origin C hs hc le_rfl (by omega) w.val

end Return

end PMix.Fixed
