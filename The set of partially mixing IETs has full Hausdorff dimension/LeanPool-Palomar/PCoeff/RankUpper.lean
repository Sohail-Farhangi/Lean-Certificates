module

public import PCoeff.RankBound
public import PCoeff.RankAperiodic
public import PCoeff.MistSums

/-! # Total upper head length of a single count class -/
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

open Prism.Hinge Prism.Hinge.Strand
variable {G : Set ℝ} {A : List (Fin k)}


theorem single_count (hp : p.Valid) (hx : ∀ i, 0 < x i) (hi : PMix.Window.Independent x)
    (hz : ∀ i, 0 < height p z i) (hd : 0 < d) (hg : MeasurableSet G)
    (h : ∀ a ∈ G, Run p x f n d a) : heads G p.top x d ≤ d := by
  let A (i : Fin k) := G ∩ frontPart p.top x i d
  have hm (i) : MeasurableSet (A i) := hg.inter (front_meas ..)
  have hf (i) : volume (A i) ≠ ∞ :=
    measure_ne_top_of_subset (show A i ⊆ G ∩ piece p.top x i from fun _ ht ↦ ⟨ht.1,ht.2.1⟩) (piece_finite G i p.top x)
  have hs (a : ℝ) (ha : a ∈ ⋃ i, A i) : a ∈ Head p x f n d ∧ a ∈ base x := by
    obtain ⟨i,hai⟩ := mem_iUnion.mp ha
    refine ⟨⟨h a hai.1,i,hai.2.1,?_⟩,
      piece_subset_base hp.1 (fun o ↦ (hp.2.2 o).1) hx i hai.2.1⟩
    exact sub_lt_iff_lt_add.mpr hai.2.2
  have hh : Pairwise (Function.onFun Disjoint A) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hij
      (piece_unique hx h₁.2.1 h₂.2.1 (hp.2.2 i).1 (hp.2.2 j).1)
  have ht := head_bound hp hx hd (A:=⋃ i, A i) (fun _ he ↦ (hs _ he).1)
    (MeasurableSet.iUnion hm) (fun _ he ↦ orbit_inj hp hx hi hz (hs _ he).2)
    (B:=∑ i, x i) (fun _ he ↦ Set.Ico_subset_Icc_self (hs _ he).2)
  rw [measureReal_iUnion_fintype hh hm hf] at ht
  exact ht

end RankBand

end PMix.Fixed
