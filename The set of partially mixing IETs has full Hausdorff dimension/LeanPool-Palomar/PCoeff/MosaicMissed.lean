module

public import PCoeff.MosaicSum
public import PCoeff.EdgeSandwich
public import PCoeff.EdgeCompl

/-! # The raw size of the unmatched set -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Mosaic
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {x y z v τ : Fin k → ℝ} {a b t s d c : ℝ} {i j w : Fin k}
  {A B U V L : List (Fin k)} {m n : ℕ}

variable {G F : Set ℝ}

variable {o : Fin k}

variable {u : List (Fin k)} {f g : ℝ → ℝ} {C : ℝ}


theorem top_share (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (hg : MeasurableSet G) :
    ∑ i, share G (piece p.top x i) = share G (base x) := by
  have he := telescope p.top hp.1 x x (fun t _ ↦ mass G t) 0 0
  have ht : p.top.toFinset = Finset.univ := by
    ext i
    simp [(hp.2.2 i).1]
  simp only [ht,zero_add,spanLen_full hp.1 (fun i ↦ (hp.2.2 i).1),mass_zero,sub_zero] at he
  exact (Finset.sum_congr rfl (fun i _ ↦ mass_piece hg hx _ i)).trans he

theorem missed (hp : p.Valid) (hx : ∀ i, 0 < x i) (hz : z ∈ cone p)
    (ha : ∀ i, a ≤ height p z i) (v : Fin k → ℝ) (s : ℝ) :
    a * share (good p x v s)ᶜ (base x) ≤
      height p z ⬝ᵥ x - value p x z v s + total p z * |s| := by
  have he := (sandwich hp hx hz v s).2
  suffices a * share (good p x v s)ᶜ (base x) + internal p x z v s ≤
      height p z ⬝ᵥ x by linarith only [this,he]
  rw [← top_share hp hx (meas_good _ _ _ _).compl,Finset.mul_sum,internal,dotProduct,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  refine (add_le_add (mul_le_mul_of_nonneg_right (ha i) measureReal_nonneg)
    (mul_le_mul_of_nonneg_left (inset_bound _ _ _ _ _).1 ?_)).trans_eq ?_
  · rw [height_eq]
    exact add_nonneg (hz.1 i) (hz.2 i)
  change height p z i * share (good p x v s)ᶜ _ + _ = _
  rw [← mul_add,add_comm,share_compl (meas_good _ _ _ _) _ hx]

end Mosaic

end PMix.Fixed
