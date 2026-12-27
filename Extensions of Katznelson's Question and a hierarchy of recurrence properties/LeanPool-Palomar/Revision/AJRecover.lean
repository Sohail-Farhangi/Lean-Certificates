module
public import Revision.AJZero

/-! All B-invariant vectors are pulled back from the initial system. This is an equality in L², not a dimension count. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial Degree Clock
open scoped BoundedContinuousFunction ComplexConjugate
namespace Joining
namespace Law
variable {Z : Process} (J : Law Z)
def cond : J.H →L[ℝ] Space Z := ContinuousLinearMap.adjoint (J.copy 0).toContinuousLinearMap

theorem cond_eq (g : J.H) (f : Space Z) : ⟪J.copy 0 f,g⟫ = ⟪f,J.cond g⟫ :=
  (ContinuousLinearMap.adjoint_inner_right (J.copy 0).toContinuousLinearMap f g).symm

theorem paired (h : Moments J) (w : Word Z) {L : Space Z} (ho : Weight.Ordinary w.x L)
    {g : J.H} (hg : ∀ n, J.U (b n) g = g) :
    ⟪(J.cyl w).vec,g⟫ = ⟪J.copy 0 L,g⟫ := by
  have hl := (ordinary h w ho).inner (tendsto_const_nhds (x:=g)) (𝕜:=ℝ)
  have he (n : ℤ) : ⟪J.U (b n) (J.cyl w).vec,g⟫ = ⟪(J.cyl w).vec,g⟫ := by
    simpa only [hg] using (J.U (b n)).inner_map_map (J.cyl w).vec g
  simp only [avg_in,he,Weight.avg_const] at hl
  exact tendsto_nhds_unique tendsto_const_nhds hl

theorem recover (h : Moments J) {g : J.H} (hg : ∀ n, J.U (b n) g = g) :
    g = J.copy 0 (J.cond g) := by
  apply sub_eq_zero.mp
  apply J.total
  intro w
  obtain ⟨L,hL⟩ := Walsh.interval_convergence w
  rw [inner_sub_right,J.paired h w hL hg,J.paired h w hL (J.copy_b _),
    (J.copy 0).inner_map_map,J.cond_eq,sub_self]

end Law
end Joining

end Katznelson.Lifting.Averaging
end
