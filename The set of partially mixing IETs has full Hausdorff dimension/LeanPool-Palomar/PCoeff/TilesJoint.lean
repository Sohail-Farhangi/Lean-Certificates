module

public import PCoeff.TilesVolume

/-! # Area score as a finite sum over adjacent labels -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Traverse
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock Matrix
open scoped Matrix Classical
variable {k n m : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {i j o w : Fin k}
  {x y z f τ : Fin k → ℝ} {A B U : List (Fin k)}
  {a b c d s t u : ℝ} {G F : Set ℝ}

namespace Tiles

theorem split_label (hx : ∀ i, 0 < x i) (hg : MeasurableSet G) (hs : G ⊆ base x)
    (hn : A.Nodup) (hf : ∀ i, i ∈ A) :
    volume.real G = ∑ i, volume.real (G ∩ piece A x i) := by
  obtain ⟨hd,he⟩ := Mosaic.raw_partition hx hn hf
  have hp : G = ⋃ i, G ∩ piece A x i := by
    rw [← inter_iUnion,he,inter_eq_self_of_subset_left hs]
  conv_lhs => rw [hp]
  exact measureReal_iUnion_fintype (fun i j h ↦ (hd h).mono inter_subset_right inter_subset_right)
    (fun _ ↦ hg.inter measurableSet_Ico) (fun i ↦ piece_finite G i A x)

def rate (p : Rows (Fin k)) (z : Fin k → ℝ) (i j : Fin k) := dn p z i + Suspend.up p z j

theorem shade_value (hp : p.Valid) (hx : ∀ i, 0 < x i) (f z : Fin k → ℝ) (s : ℝ) :
    value p x z f s = ∑ i, ∑ j, rate p z i j * volume.real (shade p x f s i j) := by
  have ht (j) : share (good p x f s) (piece p.top x j) =
      ∑ i, volume.real (shade p x f s i j) := by
    rw [share,split_label (G:=good p x f s ∩ piece p.top x j) hx ((meas_good ..).inter measurableSet_Ico)
      (inter_subset_right.trans (piece_subset_base hp.1 (fun o ↦ (hp.2.2 o).1) hx j))
      hp.2.1 (fun o ↦ (hp.2.2 o).2)]
    simp only [shade,Set.inter_assoc,Set.inter_comm (piece p.top x j)]
  have hb (i) : share (good p x f s) (piece p.bottom x i) =
      ∑ j, volume.real (shade p x f s i j) := by
    rw [share,split_label (G:=good p x f s ∩ piece p.bottom x i) hx ((meas_good ..).inter measurableSet_Ico)
      (inter_subset_right.trans (piece_subset_base hp.2.1 (fun o ↦ (hp.2.2 o).2) hx i))
      hp.1 (fun o ↦ (hp.2.2 o).1)]
    simp only [shade,Set.inter_assoc]
  simp only [value,Edge.weight,tally,rate,add_mul,Finset.sum_add_distrib,ht,hb,Finset.mul_sum]
  rw [add_comm]
  congr 1
  exact Finset.sum_comm

end Tiles

end Traverse
end PMix.Fixed
