module

public import PCoeff.TraverseRate
public import PCoeff.TraverseScale
public import PCoeff.Principal
public import PCoeff.Secondary

/-! # A possible return forces a universal return at a rescaled threshold -/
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

open Edge PMix.Fixed.Clock.Score
variable {B u b : ℝ} {f : Space k} {w : Block r A J n}

open PMix.Fixed.Order
variable {g : Gaps r A J} {H : Block r A J 1} {i j : Fin k}


variable (hb : Bent r) (hw : Swept r A)
open Traverse
variable {x' y' : Space k} {ε ρ : ℝ} {o : Fin k}


open PMix.Fixed.Mosaic

include C hs hb hw

theorem enlarged (hr : Rail r i) (he : 0 < ε) (hd : ∀ z ∈ slice J, Distinct r i z ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ u in 𝓝[>] (0:ℝ),
      possibleAt (test r A J) u ⊆ universalAt (test r A J) (K*u) := by
  let L := Speed.length A
  let D := L*(1+L)/ε^2
  have hl : 0 < L := inv_pos.mp (fee_pos C)
  have hh : 0 < D := by unfold D; positivity
  refine ⟨L*D,mul_pos hl hh,?_⟩
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (div_pos he hh))] with u hu ht H hH x' hx' y' hy'
  obtain ⟨x,hx,y,hy,hhit⟩ := hH
  obtain ⟨f,hsf,ha⟩ := mem_test.mp hhit
  refine mem_test.mpr ⟨f,hsf,?_⟩
  have hu' : 0 < u := hu
  have ht' : D*u < ε := by rw [mul_comm]; exact (lt_div_iff₀ hh).mp ht
  have hb' := (transfer_width C hs hr he hd hx hx' hsf).trans
    (missed_upper C hs hb hw (width_apply C H hx).1 hy hu'.le ha)
  have hm : Traverse.missed r (widthMap H x') f ≤ D*u := by
    rw [show D*u = (Speed.length A*(1+Speed.length A)*u)/ε^2 by
      unfold D L; ring, le_div_iff₀ (sq_pos_of_pos he),mul_comm]
    exact hb'
  rw [mul_assoc]
  exact above_of_missed C hs (width_apply C H hx').1 hy' (mul_pos hh hu').le
    (hd _ (width_apply C H hx').1).1 (hm.trans_lt ht') hm

end Return
end PMix.Fixed
