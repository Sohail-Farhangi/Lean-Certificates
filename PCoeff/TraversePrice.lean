module

public import PCoeff.TraverseInner
public import PCoeff.TraverseMass

/-! # Removing roof weights at a compact entry -/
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


theorem price_high (hp : p.Valid) (hx : ∀ i, 0 < x i) (hz : z ∈ cone p)
    (hT : total p z = 1) (G : Set ℝ) :
    Edge.weight p x z G ≤ share G (base x) := by
  have hv (U : List (Fin k)) (hu : U.Nodup) (ht : ∀ i, i ∈ U) (i : Fin k) :
      share G (piece U x i) ≤ share G (base x) :=
    measureReal_mono (inter_subset_inter (Set.Subset.refl G) (piece_subset_base hu ht hx i))
      (measure_ne_top_of_subset inter_subset_right (finite_base x))
  rw [Edge.weight,tally,tally,← Finset.sum_add_distrib]
  calc
    _ ≤ ∑ i, height p z i * share G (base x) := by
      apply Finset.sum_le_sum
      intro i _
      rw [height_eq,add_mul]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (hv _ hp.1 (fun j ↦ (hp.2.2 j).1) i) (hz.1 _))
        (mul_le_mul_of_nonneg_left (hv _ hp.2.1 (fun j ↦ (hp.2.2 j).2) i) (hz.2 _))
    _ = _ := by rw [← Finset.sum_mul,← total_eq,hT,one_mul]

theorem price_low (hp : p.Valid) (hx : ∀ i, 0 < x i) (hz : z ∈ cone p)
    (hT : total p z = 1) (hc : ∀ i, c ≤ height p z i) (f : Fin k → ℝ)
    (s : ℝ) :
    c * share (good p x f s)ᶜ (base x) ≤ Edge.weight p x z (good p x f s)ᶜ + |s| := by
  let G := (good p x f s)ᶜ
  have he : |s| = ∑ i, height p z i * |s| := by
    rw [← Finset.sum_mul,← total_eq,hT,one_mul]
  rw [split_share hp hx (meas_good ..).compl,Finset.mul_sum]
  refine le_trans ?_ (le_of_eq (congrArg (Edge.weight p x z G + ·) he.symm))
  rw [Edge.weight,tally,tally,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  apply le_trans (mul_le_mul_of_nonneg_right (hc i) measureReal_nonneg)
  rw [height_eq]
  have h₁ := mul_le_mul_of_nonneg_left (exits hp hx i f s) (hz.2 i)
  have h₂ := mul_nonneg (hz.1 i) (abs_nonneg s)
  simp only [G,share] at h₁ ⊢
  linarith only [h₁,h₂]

end Traverse
end PMix.Fixed
