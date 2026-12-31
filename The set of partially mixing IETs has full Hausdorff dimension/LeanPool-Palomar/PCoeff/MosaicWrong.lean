module

public import PCoeff.MosaicWind

/-! # The one-period pattern of inequivalent labels -/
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


def wrong (p : Rows (Fin k)) (o w i : Fin k) (x : Fin k → ℝ) :=
  {t : ℝ | ∃ j, j ≠ w ∧ t ∈ piece p.top x j ∧ keyRow p o w j ≠ keyRow p o w i}

theorem meas_wrong (p : Rows (Fin k)) (o w i : Fin k) (x : Fin k → ℝ) :
    MeasurableSet (wrong p o w i x) := by
  rw [wrong,ofPred_exists]
  apply MeasurableSet.iUnion
  intro j
  rw [ofPred_and,ofPred_and]
  exact (MeasurableSet.const _).inter (measurableSet_Ico.inter (MeasurableSet.const _))

theorem Rail.wrong_sub (h : Rail p w) (hx : ∀ j, 0 < x j) (o i : Fin k) :
    wrong p o w i x ⊆ Ico 0 (period p w x) := by
  rintro t ⟨j,hj,ht,_⟩
  exact ⟨(position_nonneg _ _ hx).trans ht.1,ht.2.trans_le (h.small_end hx hj)⟩

theorem wrong_iff (hp : p.Valid) (hx : ∀ j, 0 < x j)
    (ht : t ∈ piece p.top x j) (o w i : Fin k) :
    t ∈ wrong p o w i x ↔ j ≠ w ∧ keyRow p o w j ≠ keyRow p o w i := by
  constructor
  · rintro ⟨a,ha,hu,hb⟩
    have he := piece_unique hx ht hu (hp.2.2 j).1 (hp.2.2 a).1
    subst a; exact ⟨ha,hb⟩
  exact fun h ↦ ⟨j,h.1,ht,h.2⟩

end Mosaic

end PMix.Fixed
