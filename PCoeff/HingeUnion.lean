module

public import PCoeff.HingeInclude
public import PCoeff.HingeDyad

/-! # A logarithmic number of disjoint product bands -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

open Radial
variable {u δ : ℝ}


open Dock

theorem Fan.pack_lower (L : Fan p i j w) (hk : 2 ≤ k) (hd : 0 < d)
    (hu : u ∈ Ioo (0:ℝ) 1) :
    ENNReal.ofReal ((count u : ℝ) * u^(k-1)) * volume (nursery p i j w d) ≤
      volume (region p (packet p i j w d (Real.sqrt u) (budget k d * u)) (readWidth w)) := by
  let f := fun n ↦ band p i j w (point u n) u d
  let E := Finset.range (count u)
  have hp := hu.1
  have hm (n) : 0 < point u n := by unfold point; positivity
  have hd' : (E : Set ℕ).PairwiseDisjoint f := by
    intro m _ n _ h
    rcases lt_or_gt_of_ne h with h|h
    · exact L.separate d hp h
    exact (L.separate d hp h).symm
  refine le_trans (b:=volume (⋃ n ∈ E, f n)) ?_ (measure_mono ?_)
  · rw [measure_biUnion_finset hd' (fun n _ ↦ band_meas _ _ _ _ (hm n) hp d)]
    simp only [f,L.band_volume hk (hm _) hp d,Finset.sum_const,nsmul_eq_mul,E,
      Finset.card_range,ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,mul_assoc]
    exact le_rfl
  refine iUnion₂_subset fun n hn ↦ ?_
  obtain ⟨h₁,h₂⟩ := point_range hu (Finset.mem_range.mp hn)
  exact L.in_packet hd hp h₁ h₂ (Real.sqrt_le_one.mpr hu.2.le)

end Hinge

end Prism
end PMix.Fixed
