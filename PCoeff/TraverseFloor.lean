module

public import PCoeff.TraversePair
public import PCoeff.TraverseMass
public import PCoeff.ClockMass

/-! # The portion of a floor with failed starts -/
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


def bad (p r : Rows (Fin k)) (y x f : Fin k → ℝ) (i : Fin k) (n : ℕ) :=
  piece r.top x i ∩ (p.iet y)^[n] ⁻¹' fails p y f

def patch (p r : Rows (Fin k)) (y x f : Fin k → ℝ) (i : Fin k) (n : ℕ) :=
  (p.iet y)^[n] '' bad p r y x f i n

theorem bad_sub (p r : Rows (Fin k)) (y x f : Fin k → ℝ) (i : Fin k) (n : ℕ) :
    bad p r y x f i n ⊆ piece r.top x i := inter_subset_left

theorem bad_meas (hp : p.Valid) (hy : ∀ i, 0 < y i) (r : Rows (Fin k))
    (x f : Fin k → ℝ) (i : Fin k) (n : ℕ) :
    MeasurableSet (bad p r y x f i n) :=
  measurableSet_Ico.inter ((fails_meas hp hy f).preimage ((Order.measurable_iet p y).iterate n))

theorem floor_mass (h : Walk p l r) (hp : p.Valid) (hw : Widths l y x)
    (hy : Normalized y) (f : Fin k → ℝ) (hn : n < (itinerary l i).length) :
    MeasurableSet (patch p r y x f i n) ∧
      μ.real (patch p r y x f i n) = volume.real (bad p r y x f i n) :=
  portion h hp hw hn hy inter_subset_left (bad_meas hp hy.1 ..)

theorem floor_sub (p r : Rows (Fin k)) (y x f : Fin k → ℝ) (i : Fin k) (n : ℕ) :
    patch p r y x f i n ⊆ level p r y x i n := Set.image_mono inter_subset_left

end Traverse
end PMix.Fixed
