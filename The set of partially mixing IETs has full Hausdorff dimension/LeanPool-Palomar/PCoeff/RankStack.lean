module

public import PCoeff.RankLayer

/-! # A finite stack length bound -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace RankBand
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
open scoped Matrix
variable {k n m l : ℕ} {p : Rows (Fin k)} {x z f : Fin k → ℝ} {i j : Fin k}
  {a b c d r s t u v y : ℝ} {T : ℝ → ℝ} {U V : List (Fin k)}

open Prism.Hinge.Rank
variable {P Q : Fin n → ℝ} {σ : Equiv.Perm (Fin n)}

variable {δ : Fin n → ℝ} {G : Fin n → Set ℝ} {B L : ℝ}


theorem Wandering.stack (h : Wandering σ δ G) (hd : ∀ i, 0 ≤ δ i)
    (hg : ∀ i, MeasurableSet (G i)) (hb : ∀ i, G i ⊆ Icc L B)
    (hl : L ≤ B) (i : Fin n) (m : ℕ) :
    ∑ l ∈ Finset.range m, volume.real (G (σ^[l] i)) ≤ B + cost σ δ i m - L := by
  have hm : 0 ≤ cost σ δ i m := Finset.sum_nonneg fun _ _ ↦ hd _
  have hu : (⋃ l ∈ Finset.range m, layer σ δ G i l) ⊆ Icc L (B + cost σ δ i m) := by
    intro t ht
    obtain ⟨l,hl',ht⟩ := Set.mem_iUnion₂.mp ht
    obtain ⟨h₁,h₂⟩ := hb (σ^[l] i) (show t-cost σ δ i l ∈ _ from ht)
    have h₃ := cost_mono σ hd i (Finset.mem_range.mp hl').le
    have h₄ : 0 ≤ cost σ δ i l := Finset.sum_nonneg fun _ _ ↦ hd _
    constructor <;> linarith
  have ha : Set.PairwiseDisjoint (↑(Finset.range m)) (layer σ δ G i) := by
    intro l _ j _ hne
    rcases lt_or_gt_of_ne hne with h'|h'
    · exact h.apart i h'
    exact (h.apart i h').symm
  have hv := measureReal_mono (μ:=volume) hu (measure_Icc_lt_top.ne)
  rw [measureReal_biUnion_finset ha (fun l _ ↦ (hg _).preimage
    (measurable_id.sub_const (cost σ δ i l))) (fun l hl' ↦ (measure_mono
      ((Set.subset_biUnion_of_mem hl').trans hu)).trans_lt measure_Icc_lt_top |>.ne),Real.volume_real_Icc,
    max_eq_left (by linarith)] at hv
  simpa only [layer_vol] using hv

end RankBand

end PMix.Fixed
