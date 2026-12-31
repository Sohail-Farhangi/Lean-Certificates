module

public import PCoeff.MosaicInitial

/-! # All unprocessed tails have the same cumulative loss initially -/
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


theorem Rail.full_loss (h : Rail p w) (hx : ∀ i, 0 < x i) (hm : 0 < m)
    (hd : d = m * period p w x) (ha : d ≤ a) (ha' : a ≤ ∑ j, x j) :
    mass (lost p x (laps w m) d) a = d := by
  have hd' : 0 ≤ d := by rw [hd]; exact mul_nonneg (by positivity) (position_nonneg _ _ hx)
  have he : lost p x (laps w m) d ∩ Ico 0 a = Ico 0 d := by
    ext t
    constructor
    · rintro ⟨ht,hb⟩
      have ht' : t ∈ base x := ⟨hb.1,hb.2.trans_le ha'⟩
      exact ⟨hb.1,lt_of_not_ge (fun hn ↦ ht ((h.initial hx hm hd ht').mpr hn))⟩
    intro ht
    have ht' : t ∈ base x := ⟨ht.1,(ht.2.trans_le ha).trans_le ha'⟩
    exact ⟨fun hh ↦ ht.2.not_ge ((h.initial hx hm hd ht').mp hh),
      ht.1,ht.2.trans_le ha⟩
  rw [mass,share,he,measureReal_def,Real.volume_Ico,sub_zero,ENNReal.toReal_ofReal hd']

theorem Rail.gate_loss (h : Rail p w) (hx : ∀ i, 0 < x i) (hm : 0 < m)
    (hd : d = m * period p w x) (hD : d ≤ x w) (i : Fin k) :
    mass (lost p x (laps w m) d) (gate p i x d) = d :=
  h.full_loss hx hm hd (le_add_of_nonneg_left (position_nonneg _ _ hx))
    ((add_le_add (h.top_le hx i) hD).trans_eq (h.last_eq _))

end Mosaic

end PMix.Fixed
