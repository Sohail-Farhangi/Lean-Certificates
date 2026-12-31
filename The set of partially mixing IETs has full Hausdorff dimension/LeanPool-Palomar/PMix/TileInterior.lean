module

public import PMix.TilePlane

/-! # The cut lines have zero area -/
@[expose] public section
noncomputable section
namespace PMix.Sectors
open Set MeasureTheory
open scoped Fin.CommRing
variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n]

namespace Board
namespace Rows
variable {B : Board e n} (C : B.Rows)


theorem interior_ae : ∀ᵐ p ∂C.area, C.chart.Interior p := by
  rw [ae_iff,C.area_apply]
  have hv : volume ((range B.L ×ˢ (univ : Set ℝ)) ∪ (univ ×ˢ ({0} : Set ℝ))) = 0 := by
    change ((volume : Measure ℝ).prod volume) _ = 0
    apply measure_union_null
    · rw [Measure.prod_prod,(countable_range B.L).measure_zero volume,zero_mul]
    rw [Measure.prod_prod,measure_singleton,mul_zero]
  apply measure_mono_null _ hv
  rintro _ ⟨p,hp,rfl⟩
  have hx := p.val.1.property
  have hy := p.property
  rcases hx.1.eq_or_lt with hz|ht
  · left
    exact ⟨⟨p.val.1.val.1,by rw [read,C.top_eq,← hz,add_zero]⟩,mem_univ _⟩
  rcases hy.1.eq_or_lt with hz|hu
  · exact Or.inr ⟨mem_univ _,hz.symm⟩
  exact (hp ⟨p.val.1.val.1,p.val.1.val.2,p.val.2,⟨ht,hx.2⟩,⟨hu,hy.2⟩,
    (C.put_inside p).symm⟩).elim

end Rows
end Board
end PMix.Sectors
