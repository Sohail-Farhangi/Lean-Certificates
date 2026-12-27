module
public import Revision.ECut
public import Mathlib.Tactic.Linarith

/-! A positive event of the remote future having a strict density margin. -/
@[expose] public section
noncomputable section
namespace Katznelson.TailBound
open Finset
open Set Filter Topology Function MeasureTheory
open scoped ENNReal


variable {X : Type} {F : MeasurableSpace X} [mX : MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {A B D : Set X} {δ : ℝ}

theorem initial (hp : 0 < μ.real A) (hs : F ≤ mX) :
    ∃ (δ : ℝ) (B : Set X), 0 < δ ∧ δ ≤ 1 ∧ MeasurableSet[F] B ∧
      0 < μ.real B ∧ ∀ C, MeasurableSet[F] C → C ⊆ B → 2*δ * μ.real C ≤ μ.real (C ∩ A) := by
  have hu (C : Set X) : μ.real C ≤ 1 := by
    simpa [measureReal_def] using (measureReal_mono (μ:=μ) (Set.subset_univ C))
  let δ := μ.real A / 4
  have hd : 0 < δ := by unfold δ; linarith
  have hl : 0 ≤ 2*δ := by linarith
  obtain ⟨D,h⟩ := split μ A hl hs
  refine ⟨δ,Dᶜ,hd,by unfold δ; linarith [hu A],h.meas.compl,?_,h.high⟩
  have he := (h.low _ h.meas Set.Subset.rfl).trans (mul_le_mul_of_nonneg_left (hu D) hl)
  have hh := (measureReal_mono (μ:=μ) (show A ⊆ D ∩ A ∪ Dᶜ by grind)).trans
    (measureReal_union_le _ _)
  unfold δ at he
  linarith

end Katznelson.TailBound
end
