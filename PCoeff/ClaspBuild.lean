module

public import PCoeff.ClaspReset
public import PMix.RowCollapse

/-! # Deriving the reset inequality from entrywise positivity -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed.Clasp

open PMix.Tree PMix.Window Real Finset
open scoped Classical
variable {ι : Type*} [Fintype ι]

open Matrix PMix.Wedge
open scoped Matrix
variable {k : ℕ} {A : ι → Square k} {δ : ℝ} {x y : Row k}

open PMix.SectionMap


theorem reset_exists (ha : Lineage.Growth A δ) (he : ∀ i a b, 1 ≤ A i a b) :
    ∃ ε, Reset A ε := by
  let M := 1 + ∑ i, size (A i)
  have hs (i : ι) := (ha.adm i).nonneg.size_ge
  have hpos : 0 < M := add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun i _ ↦ hs i)
  have hle (i) : size (A i) ≤ M :=
    (single_le_sum (fun j _ ↦ hs j) (mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hr (i : ι) (x : Row k) (hx : ∀ j, 0 ≤ x j) : Spread (x ᵥ* A i) M⁻¹ := by
    intro j
    rw [inv_mul_le_iff₀ hpos]
    apply ((ha.adm i).nonneg.upper hx).trans
    rw [mul_comm M]
    exact mul_le_mul (sum_le_sum (fun a _ ↦ le_mul_of_one_le_right (hx a) (he i a j)))
      (hle i) (hs i) ((ha.adm i).nonneg.vec hx j)
  exact ⟨_,⟨inv_pos.mpr hpos,ha.dim,fun i ↦ ⟨(ha.adm i).nonneg,(ha.adm i).grows,
    (ha.adm i).unit,fun x hx _ ↦ hr i x hx⟩,ha.grows⟩,hr⟩

end PMix.Fixed.Clasp
