module

public import PCoeff.TilesPolynomial

/-! # Polynomial evaluation on a stationary section -/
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

theorem exact_score (hr : Rail r i) (hx : x ∈ slice J) (hd : Distinct r i x ε)
    (he : 0 < ε) (hf : Short H f) (z : Space k) :
    den H x * Edge.value r (widthMap H x) z f (r.jump (widthMap H x) ⬝ᵥ f) =
      Tiles.points r f (spell H) (r.jump (widthMap H x) ⬝ᵥ f ≤ 0) i x z := by
  have hn : 0 < den H x := mass_pos (C.loop H).positiveColumns.col hx.2
  rw [Tiles.score_exact (C.loop H) hs.1 (unscaled C hx H) rfl
    (slice_normal C (width_apply C H hx).1) (short_rapid C hs hf) (wide_scale C hr hx hd he H),
    mul_inv_cancel_left₀ hn.ne']

end Return
end PMix.Fixed
