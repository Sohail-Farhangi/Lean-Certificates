module

public import PCoeff.MosaicWind

/-! # The marked comparison at an offset in a small piece -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Mosaic
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {x y z v τ : Fin k → ℝ} {a b t s d c : ℝ} {i j w : Fin k}
  {A B U V L : List (Fin k)} {m n : ℕ}

variable {G F : Set ℝ}

variable {o : Fin k}


theorem from_piece (h : Axis p o w A B) (hx : ∀ i, 0 < x i)
    (hi : i ≠ w) (hj : j ≠ w) (hd : d = m * period p w x) (hD : d ≤ x w)
    (ha : a ∈ Ico 0 d) {b : ℕ} (ht : t ∈ piece p.top x j)
    (he : position p.top x i + a = t + b * period p w x) :
    turn p x (laps w m) d i a ↔ keyRow p o w j = keyRow p o w i := by
  have hr := rail_of h
  have ht' : 0 ≤ t := (position_nonneg _ _ hx).trans ht.1
  have hf := hr.stride hx (hr.entry hx hD ha i) ht' he
  have hf' : follows p x [j] t (p.iet x t) := by rw [follows,follows]; exact ⟨ht,rfl⟩
  apply one_visit h hx hj hi (follow_add hf hf') (hr.exit hx hD ha hi)
    (h.1.iet_mem hx ht) _ (wind_bound h hx (ha.2.trans_eq hd) ht' he j)
  rw [dotProduct_add,laps,dotProduct_smul,smul_eq_mul,dot_atom,dot_atom,hr.jump,hd,
    Rows.jump]
  ring

end Mosaic

end PMix.Fixed
