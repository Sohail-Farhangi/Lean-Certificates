module

public import PMix.StageTiles
public import Mathlib.Dynamics.Ergodic.Ergodic

/-! # Invariant densities on the floors of a tower -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace PMix

variable {S A : Set ℝ} {c e : ℝ}

theorem Tiles.some_dense (P : Tiles S c e) (hA : 0 < μ.real A) :
    ∃ i, (μ.real A / 2) * μ.real (P.cell i) ≤ μ.real (P.cell i ∩ A) := by
  let _ := P.finite
  have hk : A ≤ᵐ[μ] ⋃ i, P.cell i ∩ A := by
    filter_upwards [show ∀ᵐ x ∂μ, x ∈ Ico (0:ℝ) 1 from
      ae_restrict_mem measurableSet_Ico] with x hx
    intro ha
    obtain ⟨i,hi⟩ := mem_iUnion.mp (P.cover hx)
    exact mem_iUnion.mpr ⟨i,hi,ha⟩
  have he : μ.real A ≤ μ.real (⋃ i, P.cell i ∩ A) :=
    ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hk)
  by_contra! h
  have hl := (he.trans (measureReal_iUnion_fintype_le _)).trans
    (Finset.sum_le_sum fun i _ ↦ (h i).le)
  rw [← Finset.mul_sum,← measureReal_iUnion_fintype (f := P.cell)
    (fun i j hij ↦ P.disj i j hij) P.meas] at hl
  have hu : μ.real (⋃ i, P.cell i) ≤ 1 :=
    (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  linarith only [hA,hl,mul_le_mul_of_nonneg_left hu hA.le]

theorem invariant_cell {T : ℝ → ℝ} (ht : MeasurePreserving T μ μ)
    (hA : MeasurableSet A) (hi : T ⁻¹' A = A) (n : ℕ)
    {B C : Set ℝ} (hb : MeasurableSet B) (hc : MeasurableSet C)
    (hs : MapsTo (T^[n]) B C) (he : μ.real B = μ.real C) :
    μ.real (B ∩ A) = μ.real (C ∩ A) := by
  have hj : T^[n] ⁻¹' A = A := by
    clear hs
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ',preimage_comp,hi,ih]
  have hk : μ (T^[n] ⁻¹' C) ≤ μ B := by
    rw [(ht.iterate n).measure_preimage hc.nullMeasurableSet]
    exact (ENNReal.toReal_le_toReal (measure_ne_top μ _) (measure_ne_top μ _)).mp he.ge
  have hae := ae_eq_of_subset_of_measure_ge (show B ⊆ T^[n] ⁻¹' C from hs)
    hk hb.nullMeasurableSet (measure_ne_top μ _)
  rw [← (ht.iterate n).measureReal_preimage (hc.inter hA).nullMeasurableSet,
    preimage_inter,hj]
  exact measureReal_congr (hae.inter EventuallyEq.rfl)

end PMix
