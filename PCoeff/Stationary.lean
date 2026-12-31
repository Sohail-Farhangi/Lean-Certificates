module

public import PCoeff.EventSum

/-! # Stationarity for arbitrary blocks by a common enlargement -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Tape
open Pressure
variable {ι : Type} {j n m : ℕ} {l i : ℤ}

variable [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι]
  {μ : Measure (Path ι)} [IsProbabilityMeasure μ]


def segment (a : ℕ) (h : a+n ≤ m) (w : Word ι m) : Word ι n :=
  fun i ↦ w ⟨a+i.val,by omega⟩

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι] in
theorem enlarge (E : Set (Word ι n)) (l : ℤ) (a : ℕ) (h : a+n ≤ m) :
    event l E = event (l-a) (segment a h ⁻¹' E) := by
  ext ξ
  have he : segment a h (part ξ (l-a) m) = part ξ l n := by
    funext i
    change ξ (l-a+↑(a+i.val:ℕ)) = ξ (l+i.val)
    congr 1
    omega
  change part ξ l n ∈ E ↔ segment a h (part ξ (l-a) m) ∈ E
  rw [he]

theorem stationary (h : InvariantCore μ) (l i : ℤ) (E : Set (Word ι n)) :
    μ.real (event l E) = μ.real (event i E) := by
  let a := l.toNat + i.toNat
  let m := (a+n) + (-l).toNat + (-i).toNat
  have hm : a+n ≤ m := by unfold m; omega
  rw [enlarge E l a hm,enlarge E i a hm,event_sum,event_sum]
  apply tsum_congr
  intro w
  exact h _ _ m (by unfold a; omega) (by unfold a; omega) (by unfold m; omega)
    (by unfold m; omega) w.val

end Tape
end PMix.Fixed
