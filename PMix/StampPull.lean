module

public import PMix.SignedTime
public import PMix.FloorMotion

/-! # Transport between arbitrary levels of an integral tower -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Matrix
namespace PMix.Reversal
open PMix.Wedge PMix.Window PMix.Rauzy

variable {n : ℕ} {h x : Row (n+2)} {σ δ : ℝ}

namespace Stage
variable (V : Stage x h σ) {p q : Plane} {i : Fin (n+2)} {m : ℕ}

variable {a b : ℕ} {y : ℝ}

open PMix.Motion
open scoped InnerProductSpace


theorem time_up (d : ℤ) (he : d + a = b) : signed d * up b = up a := by
  change Multiplicative.ofAdd (d + -(b:ℤ)) = Multiplicative.ofAdd (-(a:ℤ))
  congr 1
  omega

theorem move_signed (hx : Normalized x) (d : ℤ)
    (ha : a < (itinerary V.word i).length) (hb : b < (itinerary V.word i).length)
    (he : d + a = b) :
    rep (evenOrder n) hx (signed d) (event (V.floorSet i b)) = event (V.floorSet i a) := by
  rw [← V.move hx hb,← V.move hx ha,← time_up d he,map_mul]
  rfl

theorem pull_prev (hx : Normalized x) (hb : a+1 < (itinerary V.word i).length) :
    rep (evenOrder n) hx (step 1) (event (V.floorSet i (a+1))) = event (V.floorSet i a) :=
  V.move_signed hx 1 (by omega) hb (by omega)

theorem paired_signed (hx : Normalized x) (d : ℤ)
    (ha : a < (itinerary V.word i).length) (hb : b < (itinerary V.word i).length)
    (he : d + a = b) (g : PMix.Motion.V) :
    ⟪event (V.floorSet i a),rep (evenOrder n) hx (signed d) g⟫_ℂ =
      ⟪event (V.floorSet i b),g⟫_ℂ := by
  rw [← V.move_signed hx d ha hb he]
  exact (rep (evenOrder n) hx (signed d)).inner_map_map _ _

end Stage
end PMix.Reversal
