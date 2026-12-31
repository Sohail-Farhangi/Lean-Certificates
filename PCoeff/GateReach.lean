module

public import PCoeff.GateTips

/-! # The rounded endpoint of any low-hit trajectory lies in the common list -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Window.Gate

open PMix.Tree PMix.Wedge Matrix Finset Real
open scoped Matrix Classical
variable {k : ℕ} {ι : Type*} {A : ι → Square k} {x y z v : Row k} {M : Square k}
  {B δ a t c : ℝ} {m n j d : ℕ}

variable (F : ℕ → Square k) (J : Finset ℕ) {R : ℝ}


variable {H : ℕ → Row k} {b : ℕ} {η : ℝ}

theorem reachable (hc : 0 < c) (hη : η+B*η < 1) (hl : n ≤ m)
    (h0 : ‖t • H b‖ ≤ exp (c*m))
    (hg : ∀ i < n, Stretch B (F i) ∧ LatticeAction (F i))
    (h : ∀ i < n, H (b+i+1) = H (b+i) ᵥ* F i)
    (hj : ((hits H η t b n).card:ℝ) ≤ c*m) :
    snap (t • H (b+n)) ∈ tips F B c m n := by
  have hh : hits H η t b n ∈ patterns c m := by
    exact mem_filter.mpr ⟨mem_powerset.mpr
      (Finset.Subset.trans (filter_subset _ _) (range_mono hl)),hj⟩
  refine mem_biUnion.mpr ⟨_,hh,?_⟩
  apply follows F _ (X:=fun i ↦ t • H (b+i)) hη _ hg
  · intro i hi
    rw [← add_assoc,h i hi,smul_vecMul]
  · exact fun i hi ha ↦ mem_filter.mpr ⟨Finset.mem_range.mpr hi,ha⟩
  simp only [add_zero]
  linarith only [h0,one_le_exp_iff.mpr (show 0 ≤ c*m by positivity)]

end PMix.Window.Gate
