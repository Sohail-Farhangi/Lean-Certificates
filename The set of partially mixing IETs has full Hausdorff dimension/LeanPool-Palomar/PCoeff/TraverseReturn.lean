module

public import PCoeff.TraverseScale
public import PCoeff.TraverseStrikes

/-! # Exact linear return formula and integer detection -/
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
include C hs

theorem short_rapid (hf : Short H f) : Rapid r r (spell H) f := by
  obtain ⟨z,hz⟩ := source_exists C hs
  exact ⟨z,fun j ↦ (fee_pos C).trans_le (source_floor C hs hz j),hf z hz⟩

theorem exact_miss (hr : Rail r i) (hx : x ∈ slice J) (hd : Distinct r i x ε)
    (he : 0 < ε) (hf : Short H f) :
    den H x * Traverse.missed r (widthMap H x) f = tallyCost r f (spell H) i x := by
  have hn : 0 < den H x := mass_pos (C.loop H).positiveColumns.col hx.2
  rw [linear_count (C.loop H) hs.1 (unscaled C hx H)
    (slice_normal C (width_apply C H hx).1) (short_rapid C hs hf) (wide_scale C hr hx hd he H),
    mul_inv_cancel_left₀ hn.ne']

theorem int_miss (hr : Rail r i) (hx : x ∈ slice J) (hd : Distinct r i x ε)
    (he : 0 < ε) (hf : Short H f) :
    ε * strikes r f (spell H) i ≤ den H x * Traverse.missed r (widthMap H x) f ∧
    den H x * Traverse.missed r (widthMap H x) f ≤ strikes r f (spell H) i := by
  rw [exact_miss C hs hr hx hd he hf]
  exact between ⟨hr,(slice_normal C hx).1,hd.1,hd.2.1,he⟩ (slice_normal C hx) _ _ _

end Return
end PMix.Fixed
