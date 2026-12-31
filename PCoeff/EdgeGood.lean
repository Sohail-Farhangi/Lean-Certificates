module

public import PCoeff.EdgeMatch

/-! # Success at a prescribed signed displacement, indexed by the right endpoint -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Edge
open PMix.Rauzy Suspend PMix.Fixed.Clock Matrix Finset
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {x y z τ : Fin k → ℝ} {a b t : ℝ} {i j : Fin k} {G : Set ℝ}

variable {u w : List (Fin k)} {v : Fin k → ℝ}


def first (s t : ℝ) := t - max s 0
def last (s t : ℝ) := t - max (-s) 0

def good (p : Rows (Fin k)) (x v : Fin k → ℝ) (s : ℝ) :=
  {t : ℝ | first s t ∈ base x ∧ last s t ∈ base x ∧ Match p x v (first s t) (last s t)}

variable {s : ℝ}

theorem first_le (s t : ℝ) : first s t ≤ t := sub_le_self _ (le_max_right _ _)
theorem last_le (s t : ℝ) : last s t ≤ t := sub_le_self _ (le_max_right _ _)

theorem good_base (h : t ∈ good p x v s) : t ∈ base x := by
  rcases le_total s 0 with hs | hs
  · simpa only [first,max_eq_right hs,sub_zero] using h.1
  simpa only [last,max_eq_right (neg_nonpos.mpr hs),sub_zero] using h.2.1

theorem common (h : Walk p l q) (hp : p.Valid) (hx : Widths l x y)
    (ht : t ∈ base y) :
    t ∈ good p x (product ℝ l *ᵥ v) s ↔ t ∈ good q y v s := by
  constructor
  · rintro ⟨ha,hb,hm⟩
    have ha' : first s t ∈ base y := ⟨ha.1,(first_le s t).trans_lt ht.2⟩
    have hb' : last s t ∈ base y := ⟨hb.1,(last_le s t).trans_lt ht.2⟩
    exact ⟨ha',hb',(correspondence h hp hx ha' hb').mp hm⟩
  rintro ⟨ha,hb,hm⟩
  exact ⟨h.base_subset hp hx ha,h.base_subset hp hx hb,(correspondence h hp hx ha hb).mpr hm⟩

end Edge

end PMix.Fixed
