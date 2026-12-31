module

public import PCoeff.MosaicFault
public import PCoeff.MosaicPrice
public import PCoeff.MosaicCredit

/-! # Precise cost of each small label for a lattice comparison -/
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


theorem fault_value (h : Axis p o w A B) (hx : ∀ i, 0 < x i)
    (hi : i ≠ w) (hd : d = m * period p w x) (hD : d ≤ x w)
    :
    fault p x (laps w m) d i = m * mismatch p o w x i := by
  have hr := rail_of h
  let G := wrong p o w i x
  let F := repeatSet (period p w x) G
  let b := position p.top x i
  have hz : G ⊆ Ico 0 (period p w x) := hr.wrong_sub hx o i
  have hg : MeasurableSet G := meas_wrong ..
  have ht : share F (Ico (0+b) (d+b)) =
      share {a | ¬ turn p x (laps w m) d i a} (Ico 0 d) :=
    translate fun _ ha ↦ (lost_iff h hx hi hd hD ha).symm
  unfold F G at ht
  rw [zero_add,add_comm d,hd,full_period hz ((hx o).trans_le (hr.small hx h.2.1)) hg
    (position_nonneg p.top i hx),measure_pattern hr hx,← hd] at ht
  rw [ht,fault]
  have hs : {a | ¬ turn p x (laps w m) d i a} ∩ Ico 0 d ⊆ Ico (x i) d := by
    rintro a ⟨ha,ha'⟩
    refine ⟨le_of_not_gt (fun hi' ↦ ha ?_),ha'.2⟩
    refine (from_piece h hx hi hi hd hD ha' (b := 0)
      (t := position p.top x i + a) ?_ (by simp)).mpr rfl
    exact ⟨le_add_of_nonneg_right ha'.1,add_lt_add_right hi' _⟩
  unfold share
  apply congrArg (fun E : Set ℝ ↦ volume.real E)
  exact Set.Subset.antisymm (inter_subset_inter_right _ (Ico_subset_Ico (hx i).le le_rfl))
    (subset_inter inter_subset_left hs)

end Mosaic

end PMix.Fixed
