module

public import PCoeff.TwinInterior

/-! # At most one strip of loss in a floor -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Traverse
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock Matrix
open scoped Matrix Classical
variable {k n m : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {i j o w : Fin k}
  {x y z f τ : Fin k → ℝ} {A B U : List (Fin k)}
  {a b c d s t u : ℝ} {G F : Set ℝ}

namespace Twins
open PMix.Fixed.Order PMix.Fixed.Mosaic


def SomeMatch (r : Rows (Fin k)) (x f : Fin k → ℝ) (d : ℝ) :=
  |r.jump x ⬝ᵥ f| ≤ d ∧ ∀ i, d < x i → height r (atom i - f) = 0

theorem strip_bound (h : Walk p l r) (hp : p.Valid) (hw : Widths l y x)
    (hy : Normalized y) (hs : s = r.jump x ⬝ᵥ f) (hf : SomeMatch r x f d)
    (hn : n < (itinerary l i).length) :
    volume.real (Tiles.bad p r y x
      ((good p y (product ℝ l *ᵥ f) s)ᶜ ∩ base y) i n) ≤ d := by
  have he : |s| ≤ d := hs.symm ▸ hf.1
  have hd := (abs_nonneg _).trans he
  let b := position r.top x i
  have hm : volume.real (Ico b (b+d)) = d := by
    rw [measureReal_def,Real.volume_Ico,add_sub_cancel_left,ENNReal.toReal_ofReal hd]
  refine le_trans (measureReal_mono ?_ (by simp)) hm.le
  intro t ht
  refine ⟨ht.1.1,?_⟩
  by_contra! hh
  have hh' : b+d < b+x i := hh.trans_lt ht.1.2
  exact ht.2.1 (inside h hp hw hy hs (hf.2 i (lt_of_add_lt_add_left hh'))
    ht.1 ((add_le_add le_rfl he).trans hh) hn)

end Twins

end Traverse
end PMix.Fixed
