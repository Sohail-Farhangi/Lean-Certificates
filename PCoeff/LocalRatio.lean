module

public import PCoeff.GroupingSign
public import PMix.RowCollapse

/-! # One projective contraction rate across a finite positive alphabet -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed.LocalTest

open PMix.Tree PMix.Window Real Finset
open scoped Classical
variable {ι : Type*} [Fintype ι] {P : Dictionary ι}
  {E F : ℕ → List ι → Prop}

open Matrix PMix.Wedge
open scoped Matrix
variable {k : ℕ} {A : ι → Square k} {δ : ℝ} {x y : Row k}

open PMix.SectionMap
theorem ratio (q : Active P A δ) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ s i j t, c * (A s)ᵀ i t ≤ (A s)ᵀ i j := by
  have hp (s : ι) (i j : Fin k) : 0 < (A s)ᵀ i j := by
    have he := q.reset s _ (axis_simple j).1 i
    rw [axis_row] at he
    exact (mul_pos q.rich.pos (zero_lt_one.trans_le ((q.rich.adm s).grows j))).trans_le he
  choose c hc hl ha using (fun s ↦ Branches.exists_row_ratio _ (hp s))
  obtain ⟨a,_,hn⟩ := exists_min_image univ c ⟨P.period,mem_univ _⟩
  exact ⟨c a,hc a,hl a,fun s i j t ↦
    (mul_le_mul_of_nonneg_right (hn s (mem_univ _)) (hp s i t).le).trans (ha s i j t)⟩

end PMix.Fixed.LocalTest
