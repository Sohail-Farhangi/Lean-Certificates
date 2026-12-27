module
public import Revision.AJPlane

/-! The scalar moment identity applied to pairs of cylinders, with complex conjugation in Lean's convention. -/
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
theorem read_append (w v : Word Z) (z : Path Z) : read (w ++ v) z = read w z * read v z := by
  induction w with
  | nil => simp [read]
  | cons l w ih =>
    obtain ⟨p,f⟩ := l
    rw [List.cons_append,read,read,ih,mul_assoc]

theorem product (w v : Word Z) : inner ℂ (J.cyl w).vec (J.cyl v).vec =
    ∫ z, read (v ++ w.conjW) z ∂(J.ξ : Measure (Path Z)) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [J.cyl_ae w,J.cyl_ae v] with z hz hv
  rw [hz,hv,RCLike.inner_apply]
  exact ((read_append v w.conjW z).trans
    (congrArg (read v z * ·) (read_bar w z))).symm

theorem initial (w v : Word Z) (n : ℤ) :
    inner ℂ (w.x n) (v.x n) = ∫ y, Word.raw (v ++ w.conjW) n y ∂Z.μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(Word.raw w n).ae,(Word.raw v n).ae] with y hw hv
  rw [Word.x,Word.x,hw,hv,RCLike.inner_apply,Word.raw_append,Word.raw_conj]

theorem real_complex {A : Process} (a c : Space A) :
    ⟪a,c⟫ = Complex.reCLM (inner ℂ a c) := by
  rw [L2.inner_def,L2.inner_def]
  simp_rw [real_inner_eq_re_inner ℂ]
  exact integral_re (L2.integrable_inner (𝕜:=ℂ) a c)

theorem ip_limit (h : Moments J) (w v : Word Z) :
    Tendsto (fun m => (Weight.block m).avg (fun n => ⟪w.x n,v.x n⟫)) atTop
      (𝓝 ⟪(J.cyl w).vec,(J.cyl v).vec⟫) := by
  have he : Tendsto (fun m => (Weight.block m).avg (fun n => inner ℂ (w.x n) (v.x n))) atTop
      (𝓝 (inner ℂ (J.cyl w).vec (J.cyl v).vec)) := by
    simp_rw [initial,product]
    exact h _
  have ht := (Complex.reCLM.continuous.tendsto _).comp he
  have eq (m : ℕ) : Complex.reCLM ((Weight.block m).avg (fun n => inner ℂ (w.x n) (v.x n))) =
      (Weight.block m).avg (fun n => ⟪w.x n,v.x n⟫) := by
    simp only [Weight.avg,map_sum,map_smul,real_complex (A:=Z)]
  rw [real_complex (A:=J.seq)]
  exact ht.congr' (Eventually.of_forall eq)
end Law
end Joining

end Katznelson.Lifting.Averaging
end
