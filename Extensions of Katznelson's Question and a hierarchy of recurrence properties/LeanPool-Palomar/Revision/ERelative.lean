module
public import Revision.ELocal
public import Revision.ESmall

/-! Uniform relative estimate via Hahn cuts, valid for any decreasing family of sigma-algebras. -/
@[expose] public section
noncomputable section
namespace Katznelson.TailBound
open Finset
open Set Filter Topology Function MeasureTheory
open scoped ENNReal


variable {X : Type} [mX : MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {A B D : Set X} {δ : ℝ}

variable {F : ℕ → MeasurableSpace X}

def Estimate (μ : Measure X) (A B : Set X) (δ ε : ℝ)
    (F : ℕ → MeasurableSpace X) (m : ℕ) :=
  ∀ C, MeasurableSet[iInf F] C → C ⊆ B →
    ∀ W, MeasurableSet[F m] W → W ⊆ C →
      δ * μ.real W - ε * μ.real C ≤ μ.real (W ∩ A)

theorem relative (ha : MeasurableSet A) (hp : 0 < μ.real A)
    (hs : ∀ i, F i ≤ mX) (hf : Antitone F) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ ε > 0, ∀ M : ℕ,
      ∃ (m : ℕ) (B : Set X), M ≤ m ∧ MeasurableSet[iInf F] B ∧ 0 < μ.real B ∧
        Estimate μ A B δ ε F m := by
  have h0 : iInf F ≤ mX := (iInf_le F 0).trans (hs 0)
  obtain ⟨δ,B,hd,hd',hb,hp',hh⟩ := initial hp h0
  refine ⟨δ,hd,hd',fun ε he M => ?_⟩
  choose E hE using fun i => split μ A hd.le (hs i)
  obtain ⟨m,hm,hl⟩ := small ha hd hs hf hb hh hE (mul_pos he hp') M
  obtain ⟨H,hH,hpH,hhH⟩ := localize h0 he hb hl
  refine ⟨m,H,hm,hH,hpH,fun C hc h' W hw hW => ?_⟩
  have h1 := (hE m).high _ (hw.diff (hE m).meas) (fun _ h => h.2)
  have h2 := measureReal_mono (μ:=μ) (show (W \ E m) ∩ A ⊆ W ∩ A from
    Set.inter_subset_inter Set.sdiff_subset Set.Subset.rfl)
  have h3 := (measureReal_mono (Set.inter_subset_inter hW Set.Subset.rfl)).trans (hhH C hc h')
  have h4 := measureReal_inter_add_sdiff (μ:=μ) (s:=W) (hs m _ (hE m).meas)
  have h5 := mul_le_mul_of_nonneg_right hd' (measureReal_nonneg (μ:=μ) (s:=W ∩ E m))
  linarith [congrArg (δ * ·) h4]

end Katznelson.TailBound
end
