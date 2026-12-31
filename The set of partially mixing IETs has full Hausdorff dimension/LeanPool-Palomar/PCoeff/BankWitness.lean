module

public import PCoeff.BankFloor

/-! # A good comparison point forced by area, not just base length -/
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


theorem inner_witness (h : Walk p l r) (hp : p.Valid) (hw : Widths l x y)
    (hx : Normalized x) (hz : ∀ i, height p z i ≤ 1)
    (hi : 0 < height r (undo l z) i) {Q : ℝ} (hQ : 0 ≤ Q)
    (he : volumeLoss p x f s < (y i - |s| - 2*Q) * height r (undo l z) i) :
    ∃ t ∈ good r y (undo l f) s, position r.top y i + Q ≤ first s t ∧
      first s t + Q < position r.top y i + y i := by
  let a := position r.top y i + Q + |s|
  let b := position r.top y i + y i - Q
  have hs := abs_nonneg s
  have hl : 0 ≤ volumeLoss p x f s := measureReal_nonneg
  have hab : b-a = y i - |s| - 2*Q := by unfold a b; ring
  have hh : ¬ Ico a b ⊆ (good r y (undo l f) s)ᶜ := by
    intro hc
    have hb (t) (ht : t ∈ Ico a b) : t ∈ piece r.top y i ∧
        first s t ∈ piece r.top y i ∧ last s t ∈ piece r.top y i := by
      have ha := ht.1
      have hd := ht.2
      unfold a at ha
      unfold b at hd
      have hu : position r.top y i + |s| ≤ t := by linarith
      have hv : t < position r.top y i + y i := by linarith
      refine ⟨⟨by linarith,hv⟩,⟨?_,(first_le ..).trans_lt hv⟩,?_,(last_le ..).trans_lt hv⟩
      · exact le_sub_iff_add_le.mpr ((add_le_add le_rfl (max_le (le_abs_self s) hs)).trans hu)
      exact le_sub_iff_add_le.mpr ((add_le_add le_rfl (max_le (neg_le_abs s) hs)).trans hu)
    have hm := floor_charge h hp hw hx hz (fun t ht ↦ (hb t ht).1) (fun t ht ↦ (hb t ht).2) hc
    rw [measureReal_def,Real.volume_Ico,ENNReal.toReal_ofReal _,hab,mul_comm] at hm
    · exact he.not_ge hm
    rw [hab]
    exact (pos_of_mul_pos_left (hl.trans_lt he) hi.le).le
  obtain ⟨t,ht,ht'⟩ := Set.not_subset.mp hh
  refine ⟨t,not_not.mp ht',?_,?_⟩
  · exact le_sub_iff_add_le.mpr ((add_le_add le_rfl (max_le (le_abs_self s) hs)).trans ht.1)
  exact lt_sub_iff_add_lt.mp ((first_le _ _).trans_lt ht.2)

end Bank

end Traverse
end PMix.Fixed
