module

public import PCoeff.RelayBound
public import PCoeff.RankUpper

/-! # The head budget over anchored labels -/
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


namespace Relay
variable {j o h : ℕ} {g v : Fin k → ℝ} {e : ℝ}


open Prism.Hinge Prism.Hinge.Strand

theorem restricted (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (hi : PMix.Window.Independent x) (hz : ∀ i, 0 < height p z i)
    (hd : 0 < d) (f : Fin k → ℝ)
    (S : Finset (Fin k)) (hh : ∀ i ∈ S, Anchored p i) :
    ∑ i ∈ S, headMass (good p x f (-d)) p.top x i d ≤ d := by
  let G := good p x f (-d)
  let A (i : Fin k) := G ∩ frontPart p.top x i d
  have hm (i) : MeasurableSet (A i) := (meas_good ..).inter (front_meas ..)
  have hf (i) : volume (A i) ≠ ∞ :=
    measure_ne_top_of_subset (show A i ⊆ G ∩ piece p.top x i from fun _ ht ↦ ⟨ht.1,ht.2.1⟩)
      (piece_finite G i p.top x)
  have hsub : (⋃ i ∈ S, A i) ⊆ good p x f (-d) := by
    intro a ha
    obtain ⟨i,_,hg⟩ := Set.mem_iUnion₂.mp ha
    exact hg.1
  have ht := measure_bound hp hx hi hz hd
    (S.measurableSet_biUnion fun i _ ↦ hm i) hsub
    (fun a ha ↦ by
      obtain ⟨i,hS,hg⟩ := Set.mem_iUnion₂.mp ha
      exact ⟨i,hh i hS,sub_lt_iff_lt_add.mpr hg.2.2,hg.2.1.1⟩)
  have hpw : Set.PairwiseDisjoint (↑S) A := by
    intro i _ j _ hij
    exact Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hij
      (piece_unique hx h₁.2.1 h₂.2.1 (hp.2.2 i).1 (hp.2.2 j).1)
  rw [measureReal_biUnion_finset hpw (fun i _ ↦ hm i) (fun i _ ↦ hf i)] at ht
  exact ht

end Relay
end RankBand
end PMix.Fixed
