module
public import Revision.ROrbit

/-! Stabilizer of the translated test profile, proper as soon as it is nonconstant. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace Reduction
open TopologicalSpace
variable {Z : Process} {K : Type} [Group K] [MetricSpace K] [CompactSpace K]
  [IsTopologicalGroup K] [MeasurableSpace K] [BorelSpace K]


namespace Profile
variable {p : Raw Z K} (u : Profile p)

def stab (w : Z.Y) : Subgroup K where
  carrier := {k | ∀ x, u.F w (k*x) = u.F w x}
  one_mem' _ := by rw [one_mul]
  mul_mem' := by
    intro k l hk hl x
    rw [mul_assoc,hk,hl]
  inv_mem' := by
    intro k hk x
    simpa using (hk (k⁻¹*x)).symm

omit [CompactSpace K] [BorelSpace K] in
theorem stab_closed (w : Z.Y) : IsClosed (u.stab w : Set K) := by
  refine RegisterAction.Stability.isClosed_setOf_forall' fun x => ?_
  exact isClosed_eq ((u.cont w).comp (continuous_id.mul continuous_const)) continuous_const

omit [CompactSpace K] [BorelSpace K] [IsTopologicalGroup K] in
theorem proper (w : Z.Y) {x y : K} (he : u.F w x ≠ u.F w y) :
    ¬ (⊤ : Subgroup K) ≤ u.stab w := by
  intro h
  have ht : x*y⁻¹ ∈ u.stab w := h (Subgroup.mem_top _)
  exact he (by simpa using ht y)

end Profile
end Reduction

end Katznelson.Lifting
end
