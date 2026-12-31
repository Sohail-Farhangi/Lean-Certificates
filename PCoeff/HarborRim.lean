module

public import PCoeff.HarborSweep
public import PCoeff.HarborPropagate

/-! # Finite sweeps are paid by the successful rim and the failures -/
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


namespace Harbor
open Traverse Traverse.Region
variable {q r : Rows (Fin k)} {e : Arrow (Fin k)} {M : List (Arrow (Fin k))}
  {y v : Fin k → ℝ} {N : ℕ}

open Prism.Hinge.Strand
variable {A G B : Set ℝ}


theorem near_sub (hp : p.Valid) (hx : ∀ i, 0 < x i) (d : ℝ) :
    near p x d ⊆ base x := iUnion_subset (fun i ↦ inter_subset_left.trans
      (piece_subset_base hp.1 (fun j ↦ (hp.2.2 j).1) hx i))

theorem near_meas (p : Rows (Fin k)) (x : Fin k → ℝ) (d : ℝ) :
    MeasurableSet (near p x d) := MeasurableSet.iUnion fun i ↦ front_meas _ _ i _

theorem near_mass (hp : p.Valid) (hx : ∀ i, 0 < x i) (hm : MeasurableSet G) (d : ℝ) :
    volume.real (G ∩ near p x d) = heads G p.top x d := by
  rw [near,Set.inter_iUnion]
  refine measureReal_iUnion_fintype ?_ (fun i ↦ hm.inter (front_meas _ _ i _))
    (fun i ↦ measure_ne_top_of_subset (fun a ha ↦
       near_sub hp hx d (mem_iUnion.mpr ⟨i,ha.2⟩)) (finite_base x))
  intro i j hij
  exact Set.disjoint_left.mpr fun _ hi hj ↦ hij (piece_unique hx hi.2.1 hj.2.1
    (hp.2.2 i).1 (hp.2.2 j).1)

theorem rim_sweep (hp : p.Valid) (hx : ∀ i, 0 < x i) (s : ℝ) (f : Fin k → ℝ) (n : ℕ) :
    volume.real (sweep (p.iet x) (base x) (near p x |s|) n) ≤
      volumeLoss p x f s + n * rim p x f s := by
  let G := good p x f s
  let B := G ∩ near p x |s|
  let F := Gᶜ ∩ base x
  let L := sweep (p.iet x) (base x) B n
  have he : sweep (p.iet x) (base x) (near p x |s|) n ⊆ F ∪ L := by
    intro a ha
    obtain ⟨j,hj,h₀,h₁⟩ := mem_iUnion₂.mp ha
    by_cases hg : a ∈ G
    · obtain ⟨i,hi,h⟩ := up_to hp hx h₁ hg (n:=j) h₀
      exact Or.inr (mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr
        (hi.trans_lt (Finset.mem_range.mp hj)),h,h₁⟩)
    exact Or.inl ⟨hg,h₁⟩
  have hf : volume (F ∪ L) ≠ ∞ :=
    measure_ne_top_of_subset (union_subset inter_subset_right (sweep_sub ..)) (finite_base x)
  refine (measureReal_mono he hf).trans ((measureReal_union_le F L).trans ?_)
  have ht := sweep_le (Mosaic.raw_preserves hp hx) ((meas_good p x f s).inter
    (near_meas p x |s|)) (inter_subset_right.trans (near_sub hp hx _)) n
  rw [near_mass hp hx (meas_good ..)] at ht
  exact add_le_add le_rfl ht

end Harbor
end RankBand
end PMix.Fixed
