module

public import PCoeff.Tape
public import PCoeff.SplitCharts

/-! # Nested compact cylinders for the incoming suspension -/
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


def rearWord (ξ : Tape.Path (Gaps r A J)) (s : ℤ) (n : ℕ) := part ξ (s-n) n

theorem rear_add (ξ : Tape.Path (Gaps r A J)) (s : ℤ) (n m : ℕ) :
    rearWord ξ s (n+m) = Fin.append (rearWord ξ (s-m) n) (rearWord ξ s m) := by
  unfold rearWord
  rw [part_add,show s-↑(n+m:ℕ)+n = s-m by omega,show s-↑(n+m:ℕ) = s-m-n by omega]

include C hs

theorem rear_compact (w : Block r A J n) : IsCompact (reverseTile w) :=
  hs.base_compact.image_of_continuousOn (act_cont (C.left.append (C.loop w)) hs.1)

theorem rear_drop (u : Block r A J n) (w : Block r A J m) :
    reverseTile (Fin.append u w) ⊆ reverseTile w := by
  rw [reverse_image C hs]
  rintro _ ⟨x,hx,rfl⟩
  rw [reverse_add C hs u w hx]
  exact (reverse_range C hs w (reverse_range C hs u hx).1).2

end Return

end PMix.Fixed
