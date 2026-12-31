module

public import PCoeff.HarborRim
public import PCoeff.RankBudget

/-! # Exact masses of collections of disjoint heads -/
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

open scoped Classical
variable {F H : Set ℝ}


variable {I J : Finset (Fin k)}

def select (p : Rows (Fin k)) (x : Fin k → ℝ) (d : ℝ) (I : Finset (Fin k)) :=
  ⋃ i ∈ I, frontPart p.top x i d

theorem select_sub (p : Rows (Fin k)) (x : Fin k → ℝ) (d : ℝ) (I : Finset (Fin k)) :
    select p x d I ⊆ near p x d :=
  iUnion₂_subset fun i _ ↦ subset_iUnion (fun j ↦ frontPart p.top x j d) i

theorem select_meas (p : Rows (Fin k)) (x : Fin k → ℝ) (d : ℝ) (I : Finset (Fin k)) :
    MeasurableSet (select p x d I) :=
  I.measurableSet_biUnion fun i _ ↦ front_meas _ _ i _

theorem part_mass (A : List (Fin k)) (hd : 0 ≤ d) (hw : d ≤ x i) :
    volume.real (frontPart A x i d) = d := by
  have he : frontPart A x i d = Ico (position A x i) (position A x i+d) := by
    ext a
    simp only [frontPart,piece,mem_inter_iff,mem_Ico,mem_Iio]
    constructor
    · exact fun h ↦ ⟨h.1.1,h.2⟩
    exact fun h ↦ ⟨⟨h.1,h.2.trans_le (add_le_add_right hw _)⟩,h.2⟩
  rw [he,Real.volume_real_Ico,add_sub_cancel_left,max_eq_left hd]

theorem select_mass (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (hd : 0 ≤ d) (hw : ∀ i, d ≤ x i) (I : Finset (Fin k)) :
    volume.real (select p x d I) = I.card * d := by
  rw [select,measureReal_biUnion_finset _ (fun i _ ↦ front_meas _ _ i _)
    (fun i _ ↦ measure_ne_top_of_subset (inter_subset_left.trans
      (piece_subset_base hp.1 (fun j ↦ (hp.2.2 j).1) hx i)) (finite_base x))]
  · rw [Finset.sum_congr rfl (fun i _ ↦ part_mass p.top hd (hw i)),Finset.sum_const,nsmul_eq_mul]
  intro i _ j _ hij
  exact Set.disjoint_left.mpr fun _ hi hj ↦ hij (piece_unique hx hi.1 hj.1
    (hp.2.2 i).1 (hp.2.2 j).1)

end Harbor
end RankBand
end PMix.Fixed
