module

public import PCoeff.MosaicPreserves

/-! # Observables supported on the small pieces -/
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


def mark (p : Rows (Fin k)) (x z : Fin k → ℝ) (t : ℝ) :=
  ∑ i, (piece p.top x i).indicator (fun _ ↦ z i) t

theorem mark_meas (p : Rows (Fin k)) (x z : Fin k → ℝ) : Measurable (mark p x z) := by
  apply Finset.measurable_fun_sum
  exact fun _ _ ↦ measurable_const.indicator measurableSet_Ico

theorem mark_eq (hp : p.Valid) (hx : ∀ i, 0 < x i) (ht : t ∈ piece p.top x i)
    (z : Fin k → ℝ) : mark p x z t = z i := by
  rw [mark,Finset.sum_eq_single i,indicator_of_mem ht]
  · intro j _ hj
    exact indicator_of_notMem (fun hi ↦ hj (piece_unique hx hi ht (hp.2.2 j).1 (hp.2.2 i).1)) _
  simp

theorem mark_bound (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (hc : 0 ≤ C) (hz : ∀ j, |z j| ≤ C) (t : ℝ) : |mark p x z t| ≤ C := by
  by_cases ht : t ∈ base x
  · obtain ⟨i,hi⟩ := hp.top_cover ht
    rw [mark_eq hp hx hi]
    exact hz i
  have he (i) : t ∉ piece p.top x i :=
    fun hi ↦ ht (piece_subset_base hp.1 (fun j ↦ (hp.2.2 j).1) hx i hi)
  simpa [mark,he] using hc

end Mosaic

end PMix.Fixed
