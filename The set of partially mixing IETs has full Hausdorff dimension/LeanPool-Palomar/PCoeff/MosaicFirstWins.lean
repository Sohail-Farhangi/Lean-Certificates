module

public import PCoeff.MosaicScore

/-! # The realized coefficient is admissible -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Mosaic
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Matrix Classical
open Return Radial PMix.SectionMap PMix.Marker PMix.Fixed.Pencil
variable {k n m : ℕ} {r p : Rows (Fin k)} {A J l b q : List (Arrow (Fin k))}
  {x y z v f τ : Space k} {s t u a c d D R M δ : ℝ} {i j w o : Fin k}
  {U V : List (Fin k)} {H : Block p A J 1}

variable (C : Return.Cut p A J) (hs : Standard p) (hb : Bent p) (hw : Swept p A)


include C hs

theorem first_wins (hl : Pad p w l) (h : Axis p o w U V)
    (hq : Walk p q p) (hf : spell H = l++q)
    (hQ : ∀ i j, 0 < product ℝ q i j)
    (hz : ∀ i, 0 < z i) (he : scene H x = product ℝ l *ᵥ z)
    (hx : x ∈ slice J) (hd : 2 * period p w z ≤ z w)
    (hu : penalty p o w z (undo l y) = u * (height p y ⬝ᵥ scene H x)) :
    Wins H u x y (product ℝ l *ᵥ atom w) := by
  apply score C hs hx (lap_short C hs hl.walk hq hf hQ h.2.1)
  · intro i
    have hi := hl.large (rail_of h) hz Nat.one_pos (by simp : period p w z = (1:ℕ) *
      period p w z) hd i
    rw [he,transport_jump hl.walk h.1,dot_atom,(rail_of h).jump,abs_neg,
      abs_of_nonneg (show 0 ≤ period p w z from position_nonneg _ _ hz)]
    exact (le_mul_of_one_le_left (position_nonneg _ _ hz) (by norm_num : (1:ℝ) ≤ 2)).trans hi
  rw [← hu,he,hl.first_loss h hz hd]

end Mosaic

end PMix.Fixed
