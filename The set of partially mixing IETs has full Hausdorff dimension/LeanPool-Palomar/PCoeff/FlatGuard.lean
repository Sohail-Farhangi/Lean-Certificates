module

public import PCoeff.TorusBudget
public import PCoeff.TorusAlign
public import PCoeff.GuardExclusion
public import PCoeff.SourceFloor

/-! # The empty guard excludes every positive coefficient on rotation returns -/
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


open PMix.Fixed.Order
variable {u : ℝ}

include C hs in
theorem flat_guard (h : Flat r) (hu : u ∈ Set.Ioo (0:ℝ) 1) (w : Block r A J n) :
    guard u w := by
  have : NeZero k := C.ne
  obtain ⟨a,b,U,h⟩ := h
  obtain ⟨δ,hd,hδ⟩ := C.right.slice_floor C.rp
  obtain ⟨c,hc,hc'⟩ := exists_between (show 1-u < 1 by linarith [hu.1])
  have hpos := (sub_pos.mpr hu.2).trans hc
  obtain ⟨N,hN,hB⟩ := Torus.budget hd hc'
  refine ⟨c,hc,hpos,Torus.dictionary k N,fun x hx z hz t ht ↦ ?_⟩
  have hy := C.contained w hx
  have h' : ∀ i, 0 < (t • x) i := fun i ↦ mul_pos ht (slice_normal C hy |>.1 i)
  have he : ∑ i, (t • x) i = t := by simp [← mul_sum,hy.2.2]
  have hl : ∀ i, δ*t ≤ (t • x) i := fun i ↦
    (mul_comm δ t).le.trans (mul_le_mul_of_nonneg_left (hδ _ hy i) ht.le)
  obtain ⟨m,n,hm,hn,hg⟩ := Torus.near h h' he hl hc' hN hB
  exact Torus.aligned h h' (height_nn (source_base C hs hz).1) hpos hm hn hg

end Return

end PMix.Fixed
