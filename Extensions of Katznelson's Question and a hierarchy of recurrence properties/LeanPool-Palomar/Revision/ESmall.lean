module
public import Revision.ELasting
public import Mathlib.Tactic.Linarith

/-! The future deficits can be made small compared to the measure of the fixed tail event. -/
@[expose] public section
noncomputable section
namespace Katznelson.TailBound
open Finset
open Set Filter Topology Function MeasureTheory
open scoped ENNReal


variable {X : Type} [mX : MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {A B D : Set X} {δ : ℝ}

variable {F : ℕ → MeasurableSpace X}

theorem small {E : ℕ → Set X} (ha : MeasurableSet A) (hd : 0 < δ)
    (hs : ∀ i, F i ≤ mX) (hf : Antitone F)
    (hb : MeasurableSet[iInf F] B)
    (hhi : ∀ C, MeasurableSet[iInf F] C → C ⊆ B → 2*δ*μ.real C ≤ μ.real (C ∩ A))
    (hc : ∀ i, Split μ A δ (F i) (E i)) {η : ℝ} (hη : 0 < η) (M : ℕ) :
    ∃ m ≥ M, μ.real (B ∩ E m) < η := by
  let D := fun i => B ∩ E i
  have h : Bad μ A δ F D :=
    ⟨hs,hf,fun i => ((iInf_le F i) _ hb).inter (hc i).meas,
      fun i C hm hh => (hc i).low C hm (hh.trans Set.inter_subset_right)⟩
  have hb' : lasting D ⊆ B := by
    intro x hx
    obtain ⟨j,_,hj⟩ := rest_iff.mp (Set.mem_iInter.mp hx 0)
    exact hj.1
  have hh := hhi _ (MeasurableSpace.measurableSet_iInf.mpr h.lasting_meas) hb'
  have he : μ.real (lasting D) ≤ 0 := by
    apply le_of_mul_le_mul_left _ hd
    linarith [h.lasting_low ha]
  have ht := limit_inter (μ:=μ) decreasing (fun i => hs i _ (h.rest_meas i))
  obtain ⟨m,hm,hm'⟩ := ((eventually_ge_atTop M).and
    (ht.eventually (gt_mem_nhds (he.trans_lt hη)))).exists
  have hs' : D m ⊆ rest D m := fun _ hx => rest_iff.mpr ⟨m,le_rfl,hx⟩
  exact ⟨m,hm,(measureReal_mono hs').trans_lt hm'⟩

end Katznelson.TailBound
end
