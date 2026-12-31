module

public import PCoeff.HingeBetween
public import PCoeff.HingeRise

/-! # The price of a loop start -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Dock
open PMix.Rauzy Return PMix.Marker Suspend Radial Matrix
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {A J l v t b : List (Arrow (Fin k))} {x y z : Space k}
  {g : Gaps r A J} {F G : Set (Space k × Space k)}

open Sector
variable {a : Space k × Space k} {P : Space k × Space k → ℝ}

open PMix.Fixed.Clock Traverse.Twins
variable {u d b' : ℝ} {i j o : Fin k}

open Prism.Hinge
variable {w : Fin k} {R δ : ℝ} {D E : Port r A J p}


namespace Port

def Long (D : Port r A J p) (i w : Fin k) (R : ℝ) :=
  ∃ x z, x ∈ raw (marked A J D.gap.val) ∧ z ∈ inlet r A ∧
    0 < ∑ j, undo D.start z j ∧
    Real.exp R * Speed.length D.start * undo D.start x i ≤ tick D.start w * undo D.start x w

theorem long_of (C : Return.Cut r A J) (hs : Standard r)
    (hx : x ∈ raw (marked A J D.gap.val)) (hz : z ∈ inlet r A)
    (hd : 0 < d) (h₀ : 0 < ∑ j, undo D.start z j)
    (h₁ : d * total p (undo D.start z) ≤ height p (undo D.start z) w)
    (h₂ : Real.exp R * undo D.start x i ≤ d * (Speed.length A)⁻¹ * undo D.start x w) :
    D.Long i w R := by
  have hw := (D.left.width_iff.mp (D.widths C hx)).1 w
  have hh := (mul_le_mul_of_nonneg_left (after_floor C hs D.left (inlet_source hz))
    hd.le).trans (h₁.trans (after_high C hs D.left (inlet_source hz) w))
  have : NeZero k := C.ne
  refine ⟨x,z,hx,hz,h₀,?_⟩
  linarith only [mul_le_mul_of_nonneg_right hh hw.le,
    mul_le_mul_of_nonneg_right h₂ (Speed.length_pos D.start).le]

theorem long_separated (C : Return.Cut r A J) (hs : Standard r) (L : Loop p i w)
    (hD : D.Long i w R) (hE : E.Long i w R) (he : D.block = E.block)
    (hne : D ≠ E) (hl : D.start.length ≤ E.start.length) :
    D.price + R ≤ E.price := by
  have hh : E.start ++ E.rest = D.start ++ D.rest := by rw [← E.form,← D.form,he]
  obtain ⟨v,hv,hr⟩ := cancel_long hh hl
  have hne' : v ≠ [] := by
    intro hh'
    rw [hh',List.append_nil] at hv
    rw [hh',List.nil_append] at hr
    exact hne (Port.ext hv.symm hr (congrFun he 0))
  obtain ⟨x,_,hx,_,_,ht⟩ := hD
  obtain ⟨_,z,_,hz,h₀,_⟩ := hE
  have hw := front_between C hv he hx
  have hb := L.paid (walk_between hv) hne' hw (rear_between C hs hv hz) h₀ D.start
  rw [← hv] at hb
  change Real.exp R * Speed.length D.start * undo D.start x i ≤
    Speed.final D.start 1 w * undo D.start x w at ht
  have : NeZero k := C.ne
  rw [price,price,← Real.exp_le_exp,Real.exp_add,
    Real.exp_log (Speed.length_pos _),Real.exp_log (Speed.length_pos _)]
  apply le_of_mul_le_mul_right _ (hw.positive i)
  linarith only [hb,ht,mul_le_mul_of_nonneg_right (Speed.component D.start w)
    (hw.positive i).le]

end Port

end Dock
end PMix.Fixed
