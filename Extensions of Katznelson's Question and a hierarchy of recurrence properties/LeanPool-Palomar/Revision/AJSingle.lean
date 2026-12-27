module
public import Revision.AJCompare

/-! Constant differences on a path are genuine iterates, tested against every bounded measurable function. -/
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
theorem equal_reads (h : Moments J) {w v : Word Z} (he : ∀ n, w.x n = v.x n) :
    read w =ᵐ[J.seq.μ] read v := by
  have hh := (link h w w).difference (link h w v) (link h v v)
  have hh' : (J.cyl w).vec = (J.cyl v).vec :=
    sub_eq_zero.mp (norm_le_zero_iff.mp (hh.bound le_rfl (fun n => by simp [he n])))
  have ha := J.cyl_ae w
  rw [hh'] at ha
  exact ha.symm.trans (J.cyl_ae v)

theorem offset (h : Moments J) (p : Poly) (m : ℤ) (a : Signal Z) :
    ∀ᵐ z : Path Z ∂J.seq.μ, a (z (p+C m)) = a (Z.R m (z p)) := by
  have he : ∀ n, Word.x [(p+C m,a)] n = Word.x [(p,a.turn m)] n := by
    intro n
    unfold Word.x; congr 1
    apply Signal.ext; intro y
    rw [Word.raw_cons,Word.raw_cons]
    simp only [eval_add,eval_C,add_comm (eval n p) m,Z.add,Signal.turn]
  simpa only [EventuallyEq,read,mul_one,Signal.turn] using! J.equal_reads h he

theorem at_constant (h : Moments J) (A : Set Z.Y) (ha : MeasurableSet A) (m : ℤ) :
    ∀ᵐ z : Path Z ∂J.seq.μ, slide Z (m,0) z 0 ∈ A ↔ Z.R m (z 0) ∈ A := by
  let a : Signal Z := ⟨A.indicator (fun _ => 1),measurable_const.indicator ha,
    1,fun y => by by_cases hy : y ∈ A <;> simp [hy]⟩
  filter_upwards [J.offset h 0 m a] with z hz
  simp only [slide,map_zero,zero_add] at *
  by_cases h1 : z (C m) ∈ A <;> by_cases h2 : Z.R m (z 0) ∈ A <;> simp_all [a]
end Law
end Joining

end Katznelson.Lifting.Averaging
end
