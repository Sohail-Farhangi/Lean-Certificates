module
public import Revision.ERelative
public import Revision.UProcess

/-! The binary future filtration and its translation-invariant remote future. -/
@[expose] public section
noncomputable section
namespace Katznelson.TailBound
open Finset
open Set Filter Topology Function MeasureTheory
open scoped ENNReal


open Lifting MeasurableSpace
variable (Z : Process) (A : Set Z.Y)

def tr (j : ℤ) (U : Set Z.Y) := Z.R j ⁻¹' U
abbrev future (j : ℤ) := generateFrom {U | ∃ i : ℤ, j ≤ i ∧ U = tr Z i A}
abbrev stages (j : ℕ) := future Z A j
abbrev remote := iInf (stages Z A)

theorem tr_sum (j k : ℤ) : tr Z j (tr Z k A) = tr Z (k+j) A := by
  ext x
  simp only [tr,Set.mem_preimage,Z.add]

theorem tr_basic {i j : ℤ} (h : j ≤ i) : MeasurableSet[future Z A j] (tr Z i A) :=
  measurableSet_generateFrom ⟨i,h,rfl⟩

theorem later : Antitone (future Z A) := by
  intro i j h
  apply generateFrom_le
  rintro _ ⟨k,hk,rfl⟩
  exact tr_basic Z A (h.trans hk)

theorem future_le (ha : MeasurableSet A) (i : ℤ) : future Z A i ≤ Z.meas := by
  apply generateFrom_le
  rintro _ ⟨k,_,rfl⟩
  exact (Z.mp k).measurable ha

theorem future_shift {i : ℤ} {U : Set Z.Y} (h : MeasurableSet[future Z A i] U) (j : ℤ) :
    MeasurableSet[future Z A (i+j)] (tr Z j U) := by
  have hm : Measurable[future Z A (i+j),future Z A i] (Z.R j) := by
    refine @measurable_generateFrom _ _ (future Z A (i+j))
      {U | ∃ k : ℤ, i ≤ k ∧ U = tr Z k A} (Z.R j) ?_
    rintro _ ⟨k,hk,rfl⟩
    change MeasurableSet[future Z A (i+j)] (tr Z j (tr Z k A))
    rw [tr_sum]
    exact tr_basic Z A (by omega)
  exact hm h

theorem remote_le (j : ℤ) : remote Z A ≤ future Z A j :=
  (iInf_le (stages Z A) j.toNat).trans (later Z A (by omega))

end Katznelson.TailBound
end
