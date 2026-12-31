module

public import PCoeff.HingePrice
public import PCoeff.DockFiber

/-! # Counting the long loops within a given gap -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Dock
open PMix.Rauzy Return PMix.Marker Suspend Radial Matrix
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {A J l v t b : List (Arrow (Fin k))} {x y z : Space k}
  {g : Gaps r A J} {F G : Set (Space k × Space k)}

open Sector
variable {a : Space k × Space k} {P : Space k × Space k → ℝ}

open PMix.Fixed.Clock Traverse.Twins
variable {u d b' : ℝ} {i j o : Fin k}

open Prism.Hinge
variable {w : Fin k} {R δ : ℝ} {D E : Port r A J p}


theorem Port.long_count (C : Return.Cut r A J) (hs : Standard r) (L : Loop p i w)
    (hR : 0 < R) (b : Block r A J 1) (W : Finset (Port r A J p))
    (h : ∀ D ∈ W, D.Long i w R ∧ D.block = b) :
    (W.card : ℝ) * R ≤ roof 1 b + R := by
  have : NeZero k := C.ne
  apply separated_card W price hR
  · exact add_nonneg (le_trans (by have := C.log_pos; positivity) (C.linear b)) hR.le
  · intro D hD
    refine ⟨D.price_nn C,?_⟩
    rw [← (h D hD).2,roof_poslen _ (by decide),D.form]
    exact add_le_add_left (Real.log_le_log (Speed.length_pos _) (Speed.length_mono _ _)) _
  intro D hD P hP hne
  have he := (h D hD).2.trans (h P hP).2.symm
  exact (le_total D.start.length P.start.length).imp
    (long_separated C hs L (h D hD).1 (h P hP).1 he hne)
    (long_separated C hs L (h P hP).1 (h D hD).1 he.symm hne.symm)

end Dock
end PMix.Fixed
