module

public import PCoeff.ThornEither
public import PCoeff.RankFaithful

/-! # Putting the successful set on the initial endpoint -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed



namespace RankBand
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
open scoped Matrix
variable {k n m l : ℕ} {p : Rows (Fin k)} {x z f : Fin k → ℝ} {i j : Fin k}
  {a b c d r s t u v y : ℝ} {T : ℝ → ℝ} {U V : List (Fin k)}


namespace Harbor
open Traverse Traverse.Region
variable {q r : Rows (Fin k)} {e : Arrow (Fin k)} {M : List (Arrow (Fin k))}
  {y v : Fin k → ℝ} {N : ℕ}

namespace Rain
variable {F G : Set ℝ}


def startSet (p : Rows (Fin k)) (x f : Fin k → ℝ) (s : ℝ) :=
  (fun a ↦ a + max s 0) ⁻¹' good p x f s

theorem start_eq (ha : a ∈ startSet p x f s) :
    a ∈ base x ∧ Match p x f a (a+s) := by
  change a + max s 0 ∈ good p x f s at ha
  have h := And.intro ha.1 ha.2.2
  rw [diff,first,add_sub_cancel_right] at h
  exact h

theorem start_loss (p : Rows (Fin k)) (x f : Fin k → ℝ) (s : ℝ) :
    volume.real (base x \ startSet p x f s) = volumeLoss p x f s := by
  have hm : MeasurableSet (startSet p x f s) :=
    (meas_good ..).preimage (measurable_id.add_const _)
  have hh : startSet p x f s ⊆ base x := fun _ h ↦ (start_eq h).1
  rw [measureReal_sdiff (μ:=volume) hh hm (finite_base x),volumeLoss,share,inter_comm,
    ← sdiff_eq,measureReal_sdiff (show good p x f s ⊆ base x from fun _ h ↦ good_base h)
      (meas_good ..) (finite_base x),startSet]
  simp only [measureReal_def,
    measure_preimage_add_right]

theorem start_run (hf : Prism.Faithful p) (ha : a ∈ startSet p x f s) :
    Run p x f ⌊∑ i, f i⌋₊ (-s) a := by
  obtain ⟨U,_,h,hv⟩ := (start_eq ha).2
  have he := sub_eq_zero.mp (hf _ hv)
  refine ⟨U,by rwa [sub_neg_eq_add],?_,he⟩
  rw [← he,Prism.Hinge.Ink.total,Nat.floor_natCast]

end Rain
end Harbor
end RankBand
end PMix.Fixed
