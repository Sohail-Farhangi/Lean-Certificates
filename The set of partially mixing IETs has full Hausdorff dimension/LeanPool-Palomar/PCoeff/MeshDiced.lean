module

public import PCoeff.MeshCrop
public import PCoeff.MeshBill

/-! # Summing disjoint wall slices on one horizontal gauge -/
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

namespace Strand
open Mosaic Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

variable {R : ℝ}

variable {S : Finset (Fin k)}

open Radial
variable {α : Type*} {F₀ : Filter α} {b₀ u₀ : α → ℝ}


abbrev Joint (k : ℕ) := (Fin k → ℝ) × (Fin k → ℝ)

def diced (i : Fin k) (Y : ℝ → Set (Joint k)) (a u : ℝ) := crop i a (Y u)

theorem diced_sum (Y : ℝ → Set (Joint k)) (hm : MeasurableSet (Y u))
    (hf : ∀ a, 0 < a → volume (diced i Y a u) ≠ ∞)
    (hu : u ∈ Ioo (0:ℝ) 1) (hy : ∀ y ∈ Y u, y.1 i ∈ Ioc u 1) :
    volume.real (Y u) / scale k u =
      (∑ m ∈ Finset.range (steps u+1), bill k (diced i Y) (point u m) u) / size u := by
  have he : Y u = ⋃ m ∈ Finset.range (steps u+1), crop i (point u m) (Y u) := by
    refine Subset.antisymm (fun y h ↦ ?_) (iUnion₂_subset fun _ _ ↦ inter_subset_left)
    obtain ⟨m,hn,hv⟩ := point_first hu (hy y h).1 (hy y h).2
    exact mem_iUnion₂.mpr ⟨m,hn,h,hv⟩
  have hd : (Finset.range (steps u+1) : Set ℕ).PairwiseDisjoint
      (fun m ↦ crop i (point u m) (Y u)) :=
    fun _ _ _ _ h ↦ crop_apart i (Y u) hu.1 h
  have ha (m : ℕ) : MeasurableSet (crop i (point u m) (Y u)) :=
    hm.inter (measurableSet_Ioc.preimage ((measurable_pi_apply i).comp measurable_fst))
  conv_lhs => rw [he,measureReal_biUnion_finset hd (fun m _ ↦ ha m)
    (fun m _ ↦ hf _ (mul_pos hu.1 (by positivity)))]
  unfold bill diced scale size
  rw [← Finset.sum_div]
  simp only [div_eq_mul_inv,_root_.mul_inv_rev]
  ring

end Strand

end Hinge

end Prism
end PMix.Fixed
