module

public import PCoeff.TraversePrice
public import PCoeff.TraverseShift

/-! # A normalized hit is equivalent up to constants to a short length deficit -/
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


include C hs

theorem loss_unit (hx : x ∈ slice J) (hy : y ∈ source r A) (hu : 0 ≤ u)
    (h : Above r x y f (1-u)) :
    Edge.weight r x y (good r x f (r.jump x ⬝ᵥ f))ᶜ ≤ u := by
  have hw := weight_compl (meas_good r x f (r.jump x ⬝ᵥ f)) r (slice_normal C hx).1 y
  have hh := h.2
  unfold Edge.value at hh
  linarith only [hh,hw,mul_le_mul_of_nonneg_left (area_normal C hs hx hy).2 hu]

include hb hw in
theorem missed_upper (hx : x ∈ slice J) (hy : y ∈ source r A) (hu : 0 ≤ u)
    (h : Above r x y f (1-u)) :
    Traverse.missed r x f ≤ Speed.length A * (1+Speed.length A) * u := by
  have hn := (slice_normal C hx).1
  have hq := source_base C hs hy
  have hp := price_low hs.1 hn hq.1 hq.2 (source_floor C hs hy) f (r.jump x ⬝ᵥ f)
  rw [← missed_eq hs.1 hn rfl] at hp
  have he := hp.trans (add_le_add (loss_unit C hs hx hy hu h) (drift C hs hb hw hu hx hy h))
  rw [inv_mul_le_iff₀ (inv_pos.mp (fee_pos C))] at he
  exact he.trans_eq (by ring)

theorem above_of_missed (hx : x ∈ slice J) (hy : y ∈ source r A) (hu : 0 ≤ u)
    (hδ : ∀ i, δ ≤ x i) (hm : Traverse.missed r x f < δ)
    (he : Traverse.missed r x f ≤ u) :
    Above r x y f (1-Speed.length A*u) := by
  have hn := slice_normal C hx
  have hr := source_base C hs hy
  have hp := price_high hs.1 hn.1 hr.1 hr.2 (good r x f (r.jump x ⬝ᵥ f))ᶜ
  rw [← missed_eq hs.1 hn.1 rfl] at hp
  have hq := weight_compl (meas_good r x f (r.jump x ⬝ᵥ f)) r hn.1 y
  constructor
  · intro i
    have ht := (hδ i).trans (Finset.single_le_sum (fun j _ ↦ (hn.1 j).le) (Finset.mem_univ i))
    exact (displacement_bound hs.1 hn.1 rfl (measureReal_nonneg.trans hm.le) ht hm).trans (hδ i)
  unfold Edge.value
  have hb' := (inv_le_iff_one_le_mul₀ (inv_pos.mp (fee_pos C))).mp (area_normal C hs hx hy).1
  linarith only [hp,he,hq,mul_le_mul_of_nonneg_left hb' hu]

end Return
end PMix.Fixed
