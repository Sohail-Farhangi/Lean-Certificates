module

public import PCoeff.FabricRight

/-! # Crossing the upper flag to the preceding column -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Fabric
open PMix.Rauzy PMix.Sectors PMix.Zip Suspend
variable {k : ℕ} {p : Rows (Fin k)} {i j : Fin k} {x z : Fin k → ℝ}
  {d g t u y : ℝ} {A : List (Fin k)}

namespace Sheet
variable (B : Sheet k)


theorem westward (q : Strip B.extent) (hu : u ∈ Ioc 0 B.d) :
    B.H.move (-u) (B.lay (B.pattern.weave q) 0) =
      B.put (B.L q.val.1+B.w q.val.1-u) q.val.2 := by
  rw [← B.glue_eq,← B.pass,add_zero,B.along_lay,← sub_eq_add_neg,B.right_stack q hu]

theorem start (p : Strip B.r) : B.lay p 0 = B.put (B.L p.val.1) p.val.2 := by
  rw [B.lay_in p ⟨le_rfl,B.pos _⟩,add_zero]

theorem west_top (i : Fin k) (hy : y ∈ Ico 0 (B.high i)) :
    West B.H B.put B.d (B.L i) y := by
  intro u hu
  obtain ⟨j,rfl⟩ := B.left.surjective i
  have hj : j ≠ B.b := by
    intro he
    rw [he,B.left_end,B.high_zero] at hy
    exact (lt_irrefl _) (hy.1.trans_lt hy.2)
  have hm : y < B.extent j := by
    rw [B.whole]
    linarith only [hy.2,B.below (B.other j)]
  let q : Strip B.extent := ⟨(j,y),hy.1,hm⟩
  have he : (B.pattern.weave q).val = (B.left j,y) := by
    change weaveRaw B.left B.other B.high B.r B.extent (j,y) = _
    simp [weaveRaw,hy.2]
  have hh := B.westward q hu
  rw [B.start,he] at hh
  change B.H.move (-u) (B.put (B.L (B.left j)) y) = B.put (B.L j+B.w j-u) y at hh
  rw [← B.step hj] at hh
  exact hh

end Sheet

end Fabric

end PMix.Fixed
