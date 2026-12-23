module
public import Witness.Returning
/-! An invariant event has the same mass on every non-reserve level. -/
@[expose] public section
noncomputable section
namespace Witness.Tower.Plan
open MeasureTheory Filter Set
variable {X : Type*} [MeasurableSpace X] {C : Clock X}
  {B : Plan C} {T : ℕ → Tile} {ε : ℕ → ℝ} {η : ℝ} {A : Set X}

def slice (B : Plan C) (j a : ℕ) := {x | B.level j x = a}
theorem slice_meas (B : Plan C) (j a : ℕ) : MeasurableSet (B.slice j a) :=
  measurableSet_eq_fun (B.meas j) measurable_const

theorem step_slice (hr : SpaceRoom C T ε η) {j i : ℕ} (hi : i+2 < C.P j) :
    B.base.act step ⁻¹' B.slice j (i+1) =ᵐ[C.R.measure] B.slice j i := by
  filter_upwards [B.ae_regular hr.heights] with x hx
  apply propext
  change B.level j (B.base.act step x) = i+1 ↔ B.level j x = i
  constructor
  · intro h
    have hm : (step⁻¹).toAdd = -1 := rfl
    have he := (local_motion (n := step⁻¹) (j := j) (live hx step)
      (by omega) (by omega) (by omega)).1
    rw [undo] at he
    omega
  · intro h
    have hm : step.toAdd = 1 := rfl
    have he := (local_motion (n := step) (j := j) hx (by omega) (by omega) (by omega)).1
    omega

theorem slice_mass (hr : SpaceRoom C T ε η) (ha : MeasurableSet A)
    (hh : B.base.act step ⁻¹' A = A) {j i : ℕ} (hi : i+1 < C.P j) :
    C.R.measure.real (A ∩ B.slice j i) = C.R.measure.real (A ∩ B.slice j 0) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hp : MeasurePreserving (B.base.act step) C.R.measure C.R.measure := B.base.preserves _
    rw [← hp.measureReal_preimage (ha.inter (B.slice_meas j (i+1))).nullMeasurableSet,
        preimage_inter,hh,← ih (by omega)]
    exact measureReal_congr ((step_slice (B := B) hr hi).mono fun _ e =>
      propext (and_congr Iff.rfl (iff_of_eq e)))

theorem slices_mass (hr : SpaceRoom C T ε η) (ha : MeasurableSet A)
    (hh : B.base.act step ⁻¹' A = A) (j : ℕ) (D : Finset ℕ)
    (hd : D ⊆ Finset.range (C.P j-1)) :
    C.R.measure.real (A ∩ (B.level j ⁻¹' (D : Set ℕ))) =
      D.card * C.R.measure.real (A ∩ B.slice j 0) := by
  have h : A ∩ (B.level j ⁻¹' (D : Set ℕ)) = ⋃ i ∈ D, A ∩ B.slice j i := by
    ext; simp [slice]
  have hm : ∀ i ∈ D, C.R.measure.real (A ∩ B.slice j i) =
      C.R.measure.real (A ∩ B.slice j 0) := by
    intro i hi
    have := Finset.mem_range.mp (hd hi)
    exact slice_mass hr ha hh (by omega)
  rw [h,measureReal_biUnion_finset]
  · rw [Finset.sum_congr rfl hm,Finset.sum_const,nsmul_eq_mul]
  · intro i _ k _ hne
    exact disjoint_left.mpr fun x hi hk => hne (Eq.trans (Eq.symm hi.2) hk.2)
  · exact fun i _ => ha.inter (B.slice_meas _ _)
end Witness.Tower.Plan
