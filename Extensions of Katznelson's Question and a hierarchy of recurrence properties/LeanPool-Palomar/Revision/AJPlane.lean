module
public import Revision.AJRealize

/-! The path law as a two-generator action; input words and single-coordinate pullbacks as L² vectors. -/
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

def plane : Plane where
  X := Path Z
  m := inferInstance
  μ := J.ξ
  prob := inferInstance
  S := slide Z
  zero := slide_zero Z
  add := slide_add Z
  mp := J.invariant

def seq : Process where
  Y := Path Z
  meas := inferInstance
  μ := J.ξ
  prob := inferInstance
  R n := slide Z (b n)
  zero := slide_zero Z
  add i j := by rw [b_add]; exact slide_add Z _ _
  mp _ := J.invariant _

abbrev H := Space J.seq

def cyl (w : Word Z) : Signal J.seq :=
  ⟨read w,read_meas w,by obtain ⟨c,_,h⟩ := bounded w; exact ⟨c,h⟩⟩

theorem coord (p : Poly) :
    MeasurePreserving (fun z : Path Z => z p) J.seq.μ Z.μ :=
  ⟨measurable_pi_apply _,congrArg ProbabilityMeasure.toMeasure (J.mark p)⟩

def copy (p : Poly) : Space Z →ₗᵢ[ℝ] J.H := Lp.compMeasurePreservingₗᵢ ℝ _ (J.coord p)
def U (v : Pair) : J.H →ₗᵢ[ℝ] J.H := Lp.compMeasurePreservingₗᵢ ℝ _ (J.invariant v)

theorem copy_ae (p : Poly) (f : Space Z) : J.copy p f =ᵐ[J.seq.μ]
    (fun x : Path Z => f (x p)) :=
  Lp.coeFn_compMeasurePreserving f (J.coord p)

theorem U_ae (a : Pair) (x : J.H) : (J.U a x : J.H) =ᵐ[J.seq.μ] x ∘ slide Z a :=
  Lp.coeFn_compMeasurePreserving x (J.invariant a)

theorem cyl_ae (w : Word Z) : (J.cyl w).vec =ᵐ[J.seq.μ] read w := (J.cyl w).ae

theorem at_zero (z : Path Z) (n : ℤ) : slide Z (b n) z 0 = z 0 := by
  simp [slide,b]

theorem copy_b (f : Space Z) (n : ℤ) : J.U (b n) (J.copy 0 f) = J.copy 0 f := by
  apply Lp.ext
  apply (J.U_ae _ _).trans
  apply EventuallyEq.trans _ (J.copy_ae _ _).symm
  filter_upwards [(J.seq.mp n).quasiMeasurePreserving.ae (J.copy_ae 0 f)] with z hz
  exact hz.trans (congrArg f (at_zero z n))

end Law
end Joining

end Katznelson.Lifting.Averaging
end
