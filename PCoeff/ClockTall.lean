module

public import PCoeff.ClockDirection
public import PCoeff.SourceFloor

/-! # Original towers become tall uniformly over every history -/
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


include C

theorem tall_list (l : List (Arrow (Fin k))) (w : List (Gaps r A J)) (i : Fin k) :
    (k:ℝ)^w.length ≤ tick (l++Rauzy.expand w) i := by
  induction w using List.reverseRecOn generalizing i with
  | nil =>
    rw [List.length_nil,pow_zero]
    rw [tick_eq]
    exact_mod_cast itinerary_pos _ _
  | append_singleton w u ih =>
    have he : l++Rauzy.expand (w++[u]) =
        (l++Rauzy.expand w ++ (J ++ u.val)) ++ A := by
      simp [Rauzy.expand,Rauzy.segment]
    rw [he,List.length_append,List.length_singleton,pow_succ']
    refine le_trans ?_ (Speed.final_lower C.lp _ i)
    refine le_trans ?_ (Speed.length_mono _ _)
    change _ ≤ ∑ j, tick (l++Rauzy.expand w) j
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
      Finset.sum_le_sum (s:=Finset.univ) fun j _ ↦ ih j

theorem tick_min (l : List (Arrow (Fin k))) (w : Block r A J n) (i : Fin k) :
    (k:ℝ)^n ≤ tick (l++spell w) i := by
  simpa only [spell,List.length_ofFn] using tall_list C l (List.ofFn w) i

end Return

end PMix.Fixed
