module

public import PCoeff.DecodeRead
public import PCoeff.DecodeMeas
public import PCoeff.TapeEvent

/-! # The inverse image of a finite block crossing the origin -/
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

variable {e : Endpoints k}


include C hs hc

theorem read_pair {w : Block r A J m} {v : Block r A J n}
    (hy : e.2 ∈ rear w) (hx : e.1 ∈ tile v) :
    part (decode r A J e) (-(m:ℤ)) (m+n) = Fin.append w v := by
  rw [part_add,neg_add_cancel,decode_front C v hx,decode_rear C hs hc w hy]

theorem origin_pre (w : Block r A J m) (v : Block r A J n) :
    decode r A J ⁻¹' letterAt (-(m:ℤ)) (Fin.append w v) =ᵐ[pairedLaw r A J]
      (tile v ×ˢ rear w) := by
  filter_upwards [law_cover C n,law_rear C hs hc m] with e ⟨v',hv⟩ ⟨w',hw⟩
  apply propext
  change part (decode r A J e) (-(m:ℤ)) (m+n) = Fin.append w v ↔ e.1 ∈ tile v ∧ e.2 ∈ rear w
  refine ⟨fun h ↦ ?_,fun h ↦ read_pair C hs hc h.2 h.1⟩
  have he : (w',v') = (w,v) := (Fin.appendEquiv (α:=Gaps r A J) m n).injective
    ((read_pair C hs hc hw hv).symm.trans h)
  cases he
  exact ⟨hv,hw⟩

theorem origin_mass (m n : ℕ) (v : Block r A J (m+n)) :
    (tapeLaw r A J).real (letterAt (-(m:ℤ)) v) = ticket v := by
  obtain ⟨⟨w,u⟩,rfl⟩ := (Fin.appendEquiv (α:=Gaps r A J) m n).surjective v
  change (tapeLaw r A J).real (letterAt (-(m:ℤ)) (Fin.append w u)) = ticket (Fin.append w u)
  rw [tapeLaw,measureReal_def,Measure.map_apply (decode_meas C hs hc) (meas_at _ _),
    ← measureReal_def,measureReal_congr (origin_pre C hs hc w u),ticket_split C hs w u]

end Return

end PMix.Fixed
