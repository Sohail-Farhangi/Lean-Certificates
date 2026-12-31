module

public import PMix.SlideFloor
public import PMix.SlideTransport
public import PMix.SlideSync
public import PMix.SlideDiscrepancy
public import PMix.SlideLower

/-! # One positive return contracts all differences of label probabilities -/
@[expose] public section
noncomputable section
namespace PMix.Zip
open PMix.Rauzy PMix.Sectors PMix.Reversal Set
open scoped Matrix

variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n] {B : Board e n}


variable {J : Subfield ℝ} {f : J} {T : Board f n} {c : ℝ}

open MeasureTheory PMix.Slicing
namespace Return
variable (C : B.Rows) (D : T.Rows)


variable {l : List (Arrow (Fin (n+1)))}
    {i : Fin (n+1)} {k : ℕ}

variable (F : Return B T c)
include F

theorem contract (hl : Walk (reversal n) l (reversal n))
    (hw : Widths l B.w (c • T.w)) (hr : c⁻¹ • T.r = B.r ᵥ* product ℝ l)
    (hp : ∀ i j, 0 < product ℝ l i j) (ht : ∀ i, T.r i ≤ 1)
    {ε b : ℝ} (he : ε ≤ 1) (he' : ∀ i, ε ≤ c*B.r i) (hb : 0 ≤ b)
    {ν σ : Measure C.Points} [IsProbabilityMeasure ν] [IsProbabilityMeasure σ]
    (hv : C.Invariant ν) (hs : C.Invariant σ)
    (hg : Gap (D.weights (ν.map (F.invert C D).symm)) (D.weights (σ.map (F.invert C D).symm)) b) :
    Gap (C.weights ν) (C.weights σ) ((1-ε)*b) := by
  intro S
  rw [C.weight_sum,C.weight_sum]
  by_cases hS : S.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS,Finset.coe_empty,preimage_empty,
      measureReal_empty,measureReal_empty,sub_zero]
    exact mul_nonneg (sub_nonneg.mpr he) hb
  let E := C.label ⁻¹' (S : Set (Fin (n+1)))
  obtain ⟨i,hi⟩ := hS
  have hm : MeasurableSet E := C.mlabel S.measurableSet
  have hu : C.Layer E := by
    intro p q hh _
    simp only [E,mem_preimage,hh]
  have hf : C.tile i ⊆ E := by
    intro p h
    change C.label p ∈ S
    rw [show C.label p = i from h]
    exact hi
  rw [← (F.transport_back C D ν).measureReal_preimage hm.nullMeasurableSet,
    ← (F.transport_back C D σ).measureReal_preimage hm.nullMeasurableSet]
  exact D.layer_gap (F.transport C D hv) (F.transport C D hs) hg
    (hm.preimage (borel C D c)) (F.back_layer C D hu) he fun j ↦
      (he' i).trans (lower C D F.pos hl hw hr (hp i j) (ht j) hf)

end Return
end PMix.Zip
