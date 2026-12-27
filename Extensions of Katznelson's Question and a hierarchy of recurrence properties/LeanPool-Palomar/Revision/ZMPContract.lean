module
public import Revision.ZMPOrtho

/-! An equivariant orthogonal projection preserves the simultaneous return property. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.ZeroMean
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
namespace Realized
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}
variable {P : Plane} {V : Times}
variable {Y : Base (B.state P.μ)} {H : Acts (B P.μ)} {x y : B P.μ}
variable {L : Module.End ℝ (B P.μ)}
theorem tiny (hp : ∀ z, (B.state P.μ).m (L z * L z) = (B.state P.μ).m (z * L z))
    (z : B P.μ) : ‖(L z).vec‖ ≤ ‖z.vec‖ := by
  have h := hp z
  rw [← B.inner,← B.inner,real_inner_self_eq_norm_sq] at h
  nlinarith [real_inner_le_norm z.vec (L z).vec,norm_nonneg z.vec,norm_nonneg (L z).vec]

theorem quiet_project (hx : Quiet V P x.vec)
    (hp : ∀ z, (B.state P.μ).m (L z * L z) = (B.state P.μ).m (z * L z))
    (he : ∀ n z, onAlg P (b n) (L z) = L (onAlg P (b n) z)) : Quiet V P (L x).vec := by
  intro n hn
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) ?_ (tendsto_iff_dist_tendsto_zero.mp (hx n hn))
  intro i
  rw [dist_eq_norm,dist_eq_norm,← toU,← toU,he]
  have hh := tiny hp (onAlg P (b (n i)) x - x)
  rw [map_sub] at hh
  exact (show ‖B.lin _ (_ - _)‖ ≤ ‖B.lin _ (_ - _)‖ from hh) |> fun ht => by
    rw [map_sub,map_sub] at ht
    exact ht
end Realized

end Katznelson.Lifting.Averaging.ZeroMean
end
