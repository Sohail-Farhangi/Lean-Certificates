module

public import PMix.TileGate

/-! # Positive mass of transitions visible in the interior of both intervals -/
@[expose] public section
noncomputable section
namespace PMix.Sectors.Board.Rows
open Set MeasureTheory Filter
open scoped Topology
variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n] {B : Board e n}
    (C : B.Rows) {ν : Measure C.Points}

open PMix.Twist PMix.Variation PMix.Zip Period
open scoped Classical Matrix
variable {z w : Book (n+1)} {p : C.Points} {s t : ℝ}

variable {i k : Fin (n+1)} {a b : ℝ}


theorem gate_mass [IsProbabilityMeasure C.area] (hab : a < b)
    (hl : B.R i ≤ a) (hu : b ≤ B.R i + B.w i) (hk : B.L k ≤ a) (hv : b ≤ B.L k+B.w k)
    (ht : 0 < t) (hi : t ≤ B.r i) (hj : t ≤ B.r k) :
    (b-a)*t ≤ C.area.real (C.gate t i k) := by
  let E := Ico (B.L i+(a-B.R i)) (B.L i+(b-B.R i)) ×ˢ Ico (B.r i-t) (B.r i)
  have hE : E ⊆ C.read '' C.gate t i k := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    change x ∈ Ico _ _ at hx
    change y ∈ Ico _ _ at hy
    have h₁ : x-B.L i ∈ Ico 0 (B.w i) := ⟨by linarith [hx.1],by linarith [hx.2]⟩
    have h₂ : B.R i+(x-B.L i) ∈ Ico (B.L k) (B.L k+B.w k) :=
      ⟨by linarith [hx.1],by linarith [hx.2]⟩
    refine ⟨_,C.enter_gate h₁ h₂ hy hi hj,?_⟩
    rw [C.on_tile h₁ ⟨(sub_nonneg.mpr hi).trans hy.1,hy.2⟩,add_sub_cancel]
  have h₀ := measure_ne_top C.area (C.gate t i k)
  rw [C.area_apply] at h₀
  rw [measureReal_def,C.area_apply]
  refine le_trans ?_ (measureReal_mono hE h₀)
  unfold E
  rw [measureReal_def,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ico,Real.volume_Ico,
    add_sub_add_left_eq_sub,sub_sub_sub_cancel_right,sub_sub_cancel,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le),ENNReal.toReal_ofReal ht.le]

end PMix.Sectors.Board.Rows
