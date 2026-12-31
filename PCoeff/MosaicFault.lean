module

public import PCoeff.MosaicWrong
public import PCoeff.MosaicOffset
public import PCoeff.MosaicPeriod

/-! # A complete short comparison is a translated periodic pattern -/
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


theorem lost_iff (h : Axis p o w A B) (hx : ∀ i, 0 < x i)
    (hi : i ≠ w) (hd : d = m * period p w x) (hD : d ≤ x w) (ha : a ∈ Ico 0 d) :
    ¬ turn p x (laps w m) d i a ↔
    a + position p.top x i ∈ repeatSet (period p w x) (wrong p o w i x) := by
  have hr := rail_of h
  obtain ⟨b,t,ht,he⟩ := select_period ((hx o).trans_le (hr.small hx h.2.1))
    (add_nonneg (position_nonneg p.top i hx) ha.1)
  have hb : t ∈ base x :=
    ⟨ht.1,ht.2.trans_le ((le_add_of_nonneg_right (hx w).le).trans_eq (hr.last_eq x))⟩
  obtain ⟨j,hj⟩ := h.1.top_cover hb
  have hj' : j ≠ w := fun e ↦ ht.2.not_ge (by subst j; exact hj.1)
  rw [from_piece h hx hi hj' hd hD ha hj he,add_comm a,he,
    mem_repeat (hr.wrong_sub hx _ _) ht,wrong_iff h.1 hx hj,and_iff_right hj']

end Mosaic

end PMix.Fixed
