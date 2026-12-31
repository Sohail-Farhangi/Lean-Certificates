module

public import PCoeff.ReverseSpeed
public import PCoeff.SourceFloor
public import PCoeff.BracketBound

/-! # Exponential shrinking in the full suspension coordinate -/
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


def extent (A : List (Arrow (Fin k))) :=
  2*(1+2*Speed.length A)*Speed.length A

include C hs

theorem reverse_image (w : Block r A J n) :
    reverseTile w = Suspend.act r (spell w) '' source r A := by
  apply Set.Subset.antisymm
  · rintro _ ⟨u,hu,rfl⟩
    exact ⟨_,⟨u,hu,rfl⟩,(Suspend.act_append C.left (C.loop w) hs.1 hu).symm⟩
  rintro _ ⟨u,hu,rfl⟩
  exact (reverse_range C hs w hu).2

theorem reverse_diam (w : Block r A J n) (x : Space k) (hx : x ∈ reverseTile w)
    (y : Space k) (hy : y ∈ reverseTile w) :
    ‖x-y‖ ≤ extent A * exp (-(-log (ratio J))*n) := by
  rw [reverse_image C hs] at hx hy
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨z,hz,rfl⟩ := hy
  have h := near_many C hs (source_near C hs hu hz) (List.ofFn w)
  rw [List.length_ofFn,inv_inv] at h
  refine (h.bound hs (C.pos_inv A).1).trans_eq ?_
  rw [neg_neg,mul_comm (log _),exp_nat_mul,exp_log C.ratio_mem.1,div_inv_eq_mul,extent]
  ring

end Return

end PMix.Fixed
