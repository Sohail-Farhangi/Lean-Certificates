module

public import PCoeff.HingeSlab

/-! # Properties of the width ranges -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

open Radial
variable {u δ : ℝ}


structure Spread (i j w : Fin k) (x : Fin k → ℝ) (a u : ℝ) : Prop where
  pos : ∀ m, 0 < x m
  cap : ∀ m, x m ≤ 2
  main : x w ∈ Ioc (1:ℝ) 2
  second : x i ∈ Ioc a (2*a)
  third : x j ≤ u
  low : ∀ m, m ≠ j → x i ≤ x m
  high : ∀ m, m ≠ w → x m ≤ 3*a

theorem Fan.spread (L : Fan p i j w) (hu : 0 < u) (ha : u ≤ a)
    (hb : 2*a ≤ 1) (hx : x ∈ slab i j w a u) : Spread i j w x a u := by
  have hh (m) : x m ∈ panes i j w a u m := hx m (mem_univ m)
  have hi : x i ∈ Ioc a (2*a) := by simpa [panes,L.ne,L.apart.1] using hh i
  have hw : x w ∈ Ioc (1:ℝ) 2 := by simpa [panes] using hh w
  have hj : x j ∈ Ioc 0 u := by simpa [panes,L.apart.2.symm] using hh j
  refine ⟨?_,?_,hw,hi,hj.2,?_,?_⟩
  all_goals
    intro m
    have hm := hh m
    unfold panes at hm
    split_ifs at hm <;> simp only [mem_Ioc] at hm <;> intros <;>
      first | contradiction | subst_vars; linarith [hi.2,hw.1]

end Hinge

end Prism
end PMix.Fixed
