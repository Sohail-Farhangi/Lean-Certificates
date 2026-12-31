module

public import PMix.TileFlat
public import PMix.PeriodOrbit

/-! # A single roof crossing realizes a prescribed transition -/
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


def gate (t : ℝ) (i k : Fin (n+1)) : Set C.Points :=
  {p | C.label p = i ∧ C.label (C.V.move t p) = k ∧ C.tallyAt t p = Pi.single i 1}

theorem enter_gate {x y : ℝ} (hx : x ∈ Ico 0 (B.w i))
    (hk : B.R i+x ∈ Ico (B.L k) (B.L k+B.w k))
    (hy : y ∈ Ico (B.r i-t) (B.r i)) (ht : t ≤ B.r i) (hu : t ≤ B.r k) :
    C.put (B.L i+x) y ∈ C.gate t i k := by
  have h₁ : y ∈ Ico 0 (B.r i) := ⟨(sub_nonneg.mpr ht).trans hy.1,hy.2⟩
  have h₂ : y+t-B.r i ∈ Ico 0 (B.r k) := ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have h₃ : B.R i+x-B.L k ∈ Ico 0 (B.w k) :=
    ⟨sub_nonneg.mpr hk.1,by linarith [hk.2]⟩
  let p := C.put (B.L i+x) y
  have he : C.V.move t p = C.put (B.L k+(B.R i+x-B.L k)) (y+t-B.r i) := by
    unfold p
    rw [C.up,add_sub_cancel,← C.over hx,add_sub_cancel]
  change C.label p = i ∧ C.label (C.V.move t p) = k ∧ C.tallyAt t p = Pi.single i 1
  refine ⟨by unfold p; rw [C.coords hx h₁]; rfl,by rw [he,C.coords h₃ h₂]; rfl,?_⟩
  have hh : Function.Injective (coord B.r) := B.indep
  apply hh
  rw [C.tally_spec,he,C.coords h₃ h₂,Period.single]
  unfold p
  rw [C.coords hx h₁]
  change y+t-(y+t-B.r i) = B.r i
  ring

end PMix.Sectors.Board.Rows
