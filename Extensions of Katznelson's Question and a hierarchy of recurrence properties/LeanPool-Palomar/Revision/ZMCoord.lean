module
public import Revision.ZMCoordinates

/-! Pointwise inner products, norms and differences in frame coordinates. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.ZeroMean
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
namespace Realized
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}
variable [IsProbabilityMeasure μ] {Y : Base (B.state μ)} {H : Acts (B μ)}
    (L : Tile Y H) {x y : B μ}
theorem coord_inner (hx : x ∈ L.space) (y : B μ) : ∀ᵐ a ∂μ,
    (Y.e (x*y)).rep a = ⟪coord L x a,coord L y a⟫ := by
  rw [conditional L hx]
  have he (i : L.I) := B.mul (Y.e (L.u i*x)) (Y.e (L.u i*y))
  filter_upwards [B.sum (fun i => Y.e (L.u i*x) * Y.e (L.u i*y)),ae_all_iff.mpr he]
    with a ha hb
  rw [ha,PiLp.inner_apply]
  apply sum_congr rfl
  intro i _
  rw [Real.inner_apply]
  exact hb i

theorem coord_norm (hx : x ∈ L.space) : ∀ᵐ a ∂μ,
    (Y.e (x*x)).rep a = ‖coord L x a‖^2 := by
  filter_upwards [coord_inner L hx x] with a ha
  rw [ha,real_inner_self_eq_norm_sq]

theorem coord_sub (x y : B μ) : ∀ᵐ a ∂μ,
    coord L (x-y) a = coord L x a - coord L y a := by
  have he (i : L.I) := B.sub (Y.e (L.u i*x)) (Y.e (L.u i*y))
  filter_upwards [ae_all_iff.mpr he] with a ha
  ext i
  change (Y.e (L.u i*(x-y))).rep a = (Y.e (L.u i*x)).rep a - (Y.e (L.u i*y)).rep a
  rw [mul_sub,map_sub]
  exact ha i
end Realized

end Katznelson.Lifting.Averaging.ZeroMean
end
