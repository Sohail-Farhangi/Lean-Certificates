module

public import PCoeff.IslandPlan

/-! # Recovering the prescribed two-sided sequence at the centers -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Islands
open Finset PMix.Window PMix.Fixed.Beds
open scoped Classical
variable {Q P : ℕ → ℕ} {K b n m i j s : ℕ} {β : Type} (Y : ℤ → β)

variable (T : Layout Q P K)
include T


theorem centered (t : ℤ) :
    ∀ᶠ i : ℕ in atTop, plan Y Q P (((mid Q P i:ℤ)+t).toNat) = some (Y t) := by
  filter_upwards [eventually_gt_atTop t.natAbs] with i hi
  have := T.long i
  rw [planned Y T (i:=i) (by unfold On mid; omega)]
  congr 2
  unfold mid; omega

theorem realizes (f : ℕ → β) :
    LimitAt (insertAt Y Q P f) (mid Q P) Y := by
  refine ⟨tendsto_atTop_mono (fun i ↦ ?_) tendsto_id, fun t ↦ ?_⟩
  · exact le_trans (early T i).le (Nat.le_add_right _ _)
  filter_upwards [centered Y T t] with i hi
  rw [insertAt,hi]; rfl

theorem around_center (t : ℤ) :
    ∀ᶠ j : ℕ in atTop, (∃ i, j = mid Q P i) →
      plan Y Q P (((j:ℤ)+t).toNat) = some (Y t) := by
  obtain ⟨m,hm⟩ := eventually_atTop.1 (centered Y T t)
  obtain ⟨n,hn⟩ := ((Set.finite_Iio m).image (mid Q P)).bddAbove
  filter_upwards [eventually_gt_atTop n] with j hj
  rintro ⟨i,rfl⟩
  apply hm
  by_contra! he
  exact hj.not_ge (hn (Set.mem_image_of_mem _ he))


end Islands

end PMix.Fixed
