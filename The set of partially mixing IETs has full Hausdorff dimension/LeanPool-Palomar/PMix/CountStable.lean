module

public import PMix.CountFirst

/-! # Stabilization of the first representative at a nonresonant limit -/
@[expose] public section
noncomputable section
namespace PMix.Twist
open MeasureTheory Filter Set PMix.Components PMix.Sectors
open scoped Topology
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {m : Measure X} {ν : Measure (X × X)} {T : Motion X}

open Tower Period
open scoped ComplexConjugate Classical Matrix
variable {d : ℕ}


variable {r : Fin d → ℝ} {y : ℝ}


theorem first_stable {R : ℕ → Fin d → ℝ} (hr : Tendsto R atTop (𝓝 r))
    (hu : Function.Injective (coord r)) (c : Count d) :
    ∀ᶠ j in atTop, first (R j) (coord (R j) c) = c := by
  obtain ⟨k,hk⟩ := codes_surj c
  have hc (a : Count d) : Tendsto (fun j ↦ coord (R j) a) atTop (𝓝 (coord r a)) := by
    change Tendsto (fun j ↦ ∑ i, a i • R j i) atTop (𝓝 (∑ i, a i • r i))
    exact tendsto_finsetSum _ fun i _ ↦ (tendsto_pi_nhds.mp hr i).const_smul _
  have h (m : Fin (k+1)) : ∀ᶠ j in atTop,
      coord (R j) (listCodes d m) = coord (R j) c → listCodes d m = c := by
    by_cases he : listCodes d m = c
    · exact Eventually.of_forall fun _ _ ↦ he
    filter_upwards [((hc (listCodes d m)).sub (hc c)).eventually_ne (sub_ne_zero.mpr (hu.ne he))] with j hj e
    exact (hj (sub_eq_zero.mpr e)).elim
  filter_upwards [eventually_all.mpr h] with j hj
  have he : ∃ m, coord (R j) (listCodes d m) = coord (R j) c := ⟨k,by rw [hk]⟩
  rw [first,dite_eq_left he]
  exact hj ⟨_,Nat.lt_succ_of_le (Nat.find_min' he (m := k) (by rw [hk]))⟩ (Nat.find_spec he)

end PMix.Twist
