module

public import PMix.Consequences
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-! The liminf of the bivariate correlations is superadditive in each test. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace PMix

variable {T : ℝ → ℝ} {q : ℕ → ℕ} {A B C D : Set ℝ}

theorem corr_union_left (hT : Measurable T) (hB : MeasurableSet B)
    (hD : MeasurableSet D) (hCD : Disjoint C D) (n : ℕ) :
    corr T (C ∪ D) B n = corr T C B n + corr T D B n := by
  unfold corr
  rw [union_inter_distrib_right]
  exact measureReal_union (hCD.mono inter_subset_left inter_subset_left)
    (hD.inter (hB.preimage (hT.iterate n)))

theorem corr_union_right (hT : Measurable T) (hA : MeasurableSet A)
    (hD : MeasurableSet D) (hCD : Disjoint C D) (n : ℕ) :
    corr T A (C ∪ D) n = corr T A C n + corr T A D n := by
  unfold corr
  rw [preimage_union, inter_union_distrib_left]
  exact measureReal_union ((hCD.preimage (T^[n])).mono inter_subset_right inter_subset_right)
    (hA.inter (hD.preimage (hT.iterate n)))

theorem corr_add_compl (hT : Measurable T)
    (hA : MeasurableSet A) (hB : MeasurableSet B) (n : ℕ) :
    corr T A B n + corr T A Bᶜ n = μ.real A := by
  rw [← corr_union_right hT hA hB.compl disjoint_compl_right]
  simp [corr]

def lowerCorr (T : ℝ → ℝ) (q : ℕ → ℕ) (A B : Set ℝ) :=
  liminf (fun j ↦ corr T A B (q j)) atTop

private theorem pair_lower_add (T : ℝ → ℝ) (q : ℕ → ℕ) (A B C D : Set ℝ) :
    lowerCorr T q A B + lowerCorr T q C D ≤
    liminf (fun j ↦ corr T A B (q j) + corr T C D (q j)) atTop := by
  exact le_liminf_add (u := fun j ↦ corr T A B (q j)) (v := fun j ↦ corr T C D (q j))
    (isBoundedUnder_of_eventually_ge (.of_forall fun j ↦ corr_nonneg T A B (q j)))
    (isBoundedUnder_of_eventually_le (.of_forall fun j ↦ corr_le T A B (q j)))
    (isBoundedUnder_of_eventually_ge (.of_forall fun j ↦ corr_nonneg T C D (q j)))
    (isCoboundedUnder_ge_of_le _ (fun j ↦ corr_le T C D (q j)))

theorem lowerCorr_union_left (hT : Measurable T) (q : ℕ → ℕ)
    (hB : MeasurableSet B) (hD : MeasurableSet D) (hCD : Disjoint C D) :
    lowerCorr T q C B + lowerCorr T q D B ≤ lowerCorr T q (C ∪ D) B := by
  simpa only [lowerCorr, corr_union_left hT hB hD hCD] using pair_lower_add T q C B D B

theorem lowerCorr_union_right (hT : Measurable T) (q : ℕ → ℕ)
    (hA : MeasurableSet A) (hD : MeasurableSet D) (hCD : Disjoint C D) :
    lowerCorr T q A C + lowerCorr T q A D ≤ lowerCorr T q A (C ∪ D) := by
  simpa only [lowerCorr, corr_union_right hT hA hD hCD] using pair_lower_add T q A C A D

end PMix
