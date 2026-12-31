module

public import PCoeff.AbsoluteNonzero

/-! # A common strictly positive quotient cone after any fixed prefix -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Absolute
open PMix.Fixed.Suspend PMix.Rauzy PMix.Window Matrix Finset
open scoped Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {e f : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {x y z : Fin k → ℝ} {t : ℝ} {i j : Fin k}

variable {s : Finset (Fin k)}


def Bright (B : Frame p) (l : List (Arrow (Fin k))) :=
  ∀ x : Fin k → ℝ, (∀ i, 0 < x i) → ∀ i ∈ B.support, 0 < B.proj (product ℝ l *ᵥ x) i

theorem brighten (hl : Walk p l p)
    (h : ∀ x : Fin k → ℝ, (∀ i, 0 < x i) → Generic p (product ℝ l *ᵥ x)) :
    ∃ B : Frame p, Bright B l := by
  have ho : ∀ i : Fin k, 0 < (1 : Fin k → ℝ) i := fun _ ↦ one_pos
  obtain ⟨y,hy,he,hi⟩ := reduce p (show 0 ≤ product ℝ l *ᵥ (1 : Fin k → ℝ)
    from fun _ ↦ (hl.product_pos ho _).le)
  have hs := h 1 ho (active y) ⟨y,active_within hy,he⟩
  let B : Frame p := ⟨active y,hi,hs⟩
  have hB : B.proj (product ℝ l *ᵥ (1 : Fin k → ℝ)) = y :=
    (B.same he.symm).trans (B.fix (active_within hy))
  refine ⟨B,fun x hx i hi ↦ ?_⟩
  by_contra! hn
  have hy' := (mem_filter.mp hi).2
  let t := -B.proj (product ℝ l *ᵥ x) i / y i
  have ht : 0 ≤ t := div_nonneg (neg_nonneg.mpr hn) hy'.le
  have he' : ∀ i, 0 < (x+t • (1 : Fin k → ℝ)) i :=
    fun j ↦ add_pos_of_pos_of_nonneg (hx j) (mul_nonneg ht (ho _).le)
  apply B.nonzero (h _ he') hi
  rw [mulVec_add,mulVec_smul,map_add,map_smul,hB,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  unfold t
  rw [div_mul_cancel₀ _ hy'.ne',add_neg_cancel]

end Absolute

end PMix.Fixed
