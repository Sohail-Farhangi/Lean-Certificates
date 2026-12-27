module
public import Revision.ZMBases
public import Revision.ZHead

/-! Coordinates of a relative Parseval frame represent its conditional Gram matrix pointwise. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.ZeroMean
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
namespace Realized
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}
theorem B.sum {ι : Type} [Fintype ι] (f : ι → B μ) :
    ∀ᵐ a ∂μ, (∑ i, f i).rep a = ∑ i, (f i).rep a := by
  classical
  suffices ∀ F : Finset ι, ∀ᵐ a ∂μ, (∑ i ∈ F, f i).rep a = ∑ i ∈ F, (f i).rep a from this univ
  intro F
  induction F using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact B.zero μ
  | @insert i s h ih =>
    filter_upwards [ih,B.add (f i) (∑ j ∈ s, f j)] with a ha he
    rw [sum_insert h,sum_insert h,he,ha]

variable [IsProbabilityMeasure μ] {Y : Base (B.state μ)} {H : Acts (B μ)}
    (L : Tile Y H) {x y : B μ}

def coord (x : B μ) (a : Ω) : EuclideanSpace ℝ L.I :=
  WithLp.toLp 2 (fun i => (Y.e (L.u i*x)).rep a)

theorem conditional (hx : x ∈ L.space) (y : B μ) :
    Y.e (x*y) = ∑ i, Y.e (L.u i*x) * Y.e (L.u i*y) := by
  calc
    _ = Y.e (L.op x * y) := by rw [L.fixed.mpr hx]
    _ = _ := by
      change Y.e ((∑ i, L.u i * Y.e (L.u i*x)) * y) = _
      rw [sum_mul,map_sum]
      apply sum_congr rfl
      intro i _
      rw [mul_comm (L.u i),mul_assoc,Y.pull _ (Y.mem _)]
end Realized

end Katznelson.Lifting.Averaging.ZeroMean
end
