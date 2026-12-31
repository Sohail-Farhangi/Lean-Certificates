module

public import PCoeff.TideReport
public import PCoeff.HarborRim

/-! # Charging a family without short returns to the original comparison -/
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

variable {q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {y X v τ : Fin k → ℝ} {K : ℝ}


namespace Spindle
open Prism

open Harbor Tide Traverse Traverse.Region
variable {M N : ℕ} {S : Set ℝ}


variable {g : ℝ} {A₀ B₀ F : Set ℝ} {m₁ m₂ : ℕ}


theorem bill (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (hF : MeasurableSet F) (hl : F ⊆ near p x |s|)
    (hd : ∀ a ∈ F, ∀ j : ℕ, 0 < j → j < N → (p.iet x)^[j] a ∉ F)
    (hh : rim p x f s ≤ |s|) :
    (N:ℝ) * (volume.real F - |s|) ≤ volumeLoss p x f s := by
  let P := p.iet x
  let W := fun j : ℕ ↦ P^[j] ⁻¹' F ∩ base x
  have he := Mosaic.raw_preserves hp hx
  have h₀ := hl.trans (near_sub hp hx _)
  have h₁ (j) : MeasurableSet (W j) :=
    (hF.preimage (he.iterate j).measurable).inter measurableSet_Ico
  have aux (i j : ℕ) (hi : i ∈ Finset.range N) (hj : j < i)
      (a : ℝ) (ha : a ∈ W i) (hb : a ∈ W j) : False := by
    have hn := Finset.mem_range.mp hi
    apply hd _ hb.1 (i-j) (by omega) (by omega)
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hj.le]
    exact ha.1
  have hd' : ((Finset.range N) : Set ℕ).PairwiseDisjoint W := by
    intro i hi j hj hij
    apply Set.disjoint_left.mpr
    intro a ha hb
    exact (lt_or_gt_of_ne hij).elim (fun h ↦ aux _ _ hj h a hb ha) (fun h ↦ aux _ _ hi h a ha hb)
  have hv : volume.real (sweep P (base x) F N) = N * volume.real F := by
    change volume.real (⋃ j ∈ Finset.range N, W j) = _
    rw [measureReal_biUnion_finset hd' (fun j _ ↦ h₁ j)
      (fun j _ ↦ measure_ne_top_of_subset inter_subset_right (finite_base x))]
    simp only [W,P,pull he hF h₀,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have hh' : sweep P (base x) F N ⊆ sweep P (base x) (near p x |s|) N :=
    iUnion₂_mono (fun _ _ ↦ inter_subset_inter (preimage_mono hl) Subset.rfl)
  have hu := (measureReal_mono hh' (measure_ne_top_of_subset (sweep_sub ..)
    (finite_base x))).trans (rim_sweep hp hx s f N)
  rw [hv] at hu
  linarith only [hu,mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) N)]

end Spindle
end RankBand
end PMix.Fixed
