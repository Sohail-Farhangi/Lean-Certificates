module

public import PCoeff.RollList
public import PCoeff.RollHeight

/-! # Comparison of induced integer and auxiliary height rows -/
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

open PMix.Fixed.Clock
variable {d : ℝ}


include C hs

theorem roll_start (l : List (Arrow (Fin k))) (hz : z ∈ source r A) :
    ∃ d : ℝ, 0 ≤ d ∧ ∀ n, ∀ w : Block r A J n,
      Close (height r (Suspend.act r (spell w) z)) (direction (l++spell w)) (shrink J ^ n * d) := by
  have : NeZero k := C.ne
  obtain ⟨d,hd,h⟩ := start l (source_base C hs hz) fun i ↦
    (C.pos_inv A).1.trans_le (source_floor C hs hz i)
  refine ⟨d,hd,fun n w ↦ ?_⟩
  rw [roll_height (C.loop w) hs.1,direction_append]
  simpa only [spell,List.length_ofFn] using roll_list C (height_mem (source_base C hs hz))
    (direction_mem l) h hd (List.ofFn w)

end Return

end PMix.Fixed
