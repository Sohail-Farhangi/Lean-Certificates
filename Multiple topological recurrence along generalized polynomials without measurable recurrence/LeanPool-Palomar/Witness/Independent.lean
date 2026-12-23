module
public import Witness.LevelMass
/-! Independence of an invariant event from every generating cylinder. -/
@[expose] public section
noncomputable section
namespace Witness.Tower.Plan
open MeasureTheory Filter Set
variable {X : Type*} [MeasurableSpace X] {C : Clock X}
  {B : Plan C} {T : ℕ → Tile} {ε : ℕ → ℝ} {η : ℝ} {A : Set X}


theorem zero_bound (hr : SpaceRoom C T ε η) (ha : MeasurableSet A)
    (hh : B.base.act step ⁻¹' A = A) (j : ℕ) :
    C.P j * C.R.measure.real (A ∩ B.slice j 0) ≤ C.R.measure.real A + 1/(C.P j : ℝ) := by
  have hm := slices_mass hr ha hh j (Finset.range (C.P j-1)) (by rfl)
  have hp := C.positive j
  rw [Finset.card_range,Nat.cast_sub hp,Nat.cast_one] at hm
  have h1 := measureReal_mono (μ := C.R.measure) (inter_subset_left (s := A)
    (t := B.level j ⁻¹' ((Finset.range (C.P j-1)) : Set ℕ)))
  have h2 := (measureReal_mono (μ := C.R.measure)
    (inter_subset_right (s := A) (t := B.slice j 0))).trans_eq (B.point j 0 hp)
  linarith

theorem invariant_bound (hr : SpaceRoom C T ε η) (ha : MeasurableSet A)
    (hh : B.base.act step ⁻¹' A = A) (j : ℕ) (D : Set ℕ) :
    C.R.measure.real (A ∩ (B.level j ⁻¹' D)) ≤
      C.R.measure.real (B.level j ⁻¹' D) * C.R.measure.real A + 2/(C.P j : ℝ) := by
  classical
  let I := (Finset.range (C.P j-1)).filter (· ∈ D)
  let F := B.level j ⁻¹' (I : Set ℕ)
  let G := B.level j ⁻¹' D
  have hp := C.positive j
  have hs : I ⊆ Finset.range (C.P j-1) := Finset.filter_subset _ _
  have hi : F ⊆ G := by
    intro x hx
    change B.level j x ∈ I at hx
    change B.level j x ∈ D
    exact (Finset.mem_filter.mp hx).2
  have hn : A ∩ G ⊆ (A ∩ F) ∪ B.slice j (C.P j-1) := by
    rintro x ⟨hx,hg⟩
    have := B.bound j x
    by_cases hy : B.level j x = C.P j-1
    · exact Or.inr hy
    exact Or.inl ⟨hx,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hg⟩⟩
  have he : C.R.measure.real (A ∩ F) =
      C.R.measure.real F * (C.P j * C.R.measure.real (A ∩ B.slice j 0)) := by
    unfold F
    rw [slices_mass hr ha hh j I hs,B.mass j I (hs.trans (Finset.range_mono (by omega))),
      ← mul_assoc,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hp.ne')]
  have h1 := (measureReal_mono (μ := C.R.measure) hn).trans (measureReal_union_le _ _)
  have h2 := mul_le_mul_of_nonneg_left (zero_bound hr ha hh j)
    (measureReal_nonneg (μ := C.R.measure) (s := F))
  have h3 := mul_le_mul_of_nonneg_right (measureReal_mono (μ := C.R.measure) hi)
    (measureReal_nonneg (μ := C.R.measure) (s := A))
  have h4 := mul_le_of_le_one_left (by positivity : (0:ℝ) ≤ 1/C.P j)
    (measureReal_le_one (μ := C.R.measure) (s := F))
  have h5 : C.R.measure.real (B.slice j (C.P j-1)) = 1/(C.P j : ℝ) :=
    B.point _ _ (by omega)
  change C.R.measure.real (A ∩ G) ≤ C.R.measure.real G * _ + _
  rw [show 2/(C.P j : ℝ) = 2*(1/C.P j) by rw [mul_one_div]]
  rw [mul_add] at h2
  linarith
end Witness.Tower.Plan
