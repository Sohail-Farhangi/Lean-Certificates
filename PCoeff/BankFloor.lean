module

public import PCoeff.BankCarry
public import PCoeff.TimeShort

/-! # Loss on an interior set is paid on every floor -/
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

namespace Bank
open Prism Region
variable {D T K E R : ℝ} {h g : Fin k → ℝ}


theorem floor_charge (h : Walk p l r) (hp : p.Valid) (hw : Widths l x y)
    (hx : Normalized x) (hz : ∀ i, height p z i ≤ 1)
    (h₁ : G ⊆ piece r.top y i) (h₂ : ∀ a ∈ G, first s a ∈ piece r.top y i ∧
      last s a ∈ piece r.top y i) (h₃ : G ⊆ (good r y (undo l f) s)ᶜ) :
    height r (undo l z) i * volume.real G ≤ volumeLoss p x f s := by
  let F := (good p x f s)ᶜ ∩ base x
  have hm : MeasurableSet F := (meas_good ..).compl.inter measurableSet_Ico
  have hb (n) (hn : n < (itinerary l i).length) :
      G ⊆ Tiles.bad p r x y F i n := by
    intro t ht
    obtain ⟨ha,hb⟩ := h₂ t ht
    have hr := h.valid hp
    have ht' := h₁ ht
    refine ⟨ht',?_,h.level_base hp hw i n ⟨t,ht',rfl⟩⟩
    intro hh
    apply h₃ ht
    apply (common h hp hw (piece_subset_base hr.1 (fun j ↦ (hr.2.2 j).1)
      (h.width_iff.mp hw).1 i ht')).mp
    rw [cancel h]
    exact (carry hp hx.1 (read_letter h hp hw ha) (read_letter h hp hw hb)
      (read_letter h hp hw ht') hn.le).mpr hh
  change _ ≤ volume.real F
  rw [Tiles.count h hp hw hx inter_subset_right hm,← cost_label h hp]
  refine le_trans (mul_le_mul_of_nonneg_right (Return.cost_cap hz _) measureReal_nonneg) ?_
  refine le_trans ?_ (Finset.single_le_sum
    (fun j _ ↦ Finset.sum_nonneg (fun n _ ↦ measureReal_nonneg)) (Finset.mem_univ i))
  calc
    _ = ∑ _n ∈ Finset.range (itinerary l i).length, volume.real G := by simp
    _ ≤ _ := by
      refine Finset.sum_le_sum fun n hn ↦ measureReal_mono (hb n (Finset.mem_range.mp hn)) ?_
      exact measure_ne_top_of_subset inter_subset_left (by simp [piece])

end Bank

end Traverse
end PMix.Fixed
