module

public import PCoeff.Regenerate

/-! # The second copy pays the stopping-word probability -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Radial
open scoped Classical
variable {ι : Type*} [Fintype ι] {P : Law ι} {L : ℝ}

namespace Cut
variable (A : Cut P) (U : Set ι) (F : ι → ι → ℝ)


theorem resample_piece (hp : ∀ a i, A.put a i ∈ U ↔ a ∈ U) :
    P.avg (fun i ↦ P.avg (A.piece U F i)) =
    P.avg (fun a ↦ A.weight a * P.avg fun i ↦ P.avg fun j ↦ A.kernel U F a i j) := by
  rw [A.resample]
  refine P.congr fun a ↦ ?_
  rw [weight,← P.event]
  refine P.congr fun b ↦ ?_
  simp only [Set.mem_ofPred_eq]
  by_cases he : A.put a = A.put b
  · simp only [piece,hp,A.forget,kernel,← he,and_true,ite_true]
  simp only [piece,hp,A.forget,he,and_false,ite_false,Law.const]

theorem piece_bound (hp : ∀ a i, A.put a i ∈ U ↔ a ∈ U)
    (hw : ∀ a ∈ U, A.weight a ≤ L) (hf : ∀ i j, 0 ≤ F i j) :
    P.avg (fun i ↦ P.avg (A.piece U F i)) ≤
    L * P.avg (fun a ↦ P.avg fun i ↦ P.avg fun j ↦ A.kernel U F a i j) := by
  rw [A.resample_piece U F hp, ← P.left]
  refine P.mono fun a ↦ ?_
  by_cases ha : a ∈ U
  · simp only [kernel,ha,ite_true]
    exact mul_le_mul_of_nonneg_right (hw a ha) (P.pos fun i ↦ P.pos fun j ↦ hf _ _)
  simp only [kernel,ha,ite_false,Law.const,mul_zero,le_refl]

end Cut

end Radial

end PMix.Fixed
