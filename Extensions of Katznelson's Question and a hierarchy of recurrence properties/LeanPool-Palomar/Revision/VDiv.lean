module
public import Revision.VGroup
public import Revision.VPreserve

/-! Recovering division from all the fiberwise distance tests. -/
@[expose] public section
noncomputable section
namespace Katznelson.Hull
open Finset
open Set TopologicalSpace Filter Topology Function



open Drive
variable {X Y : Type} [MetricSpace X] [CompactSpace X] [TopologicalSpace Y] [T2Space Y]
    {T : System X} [Fact (Distal T)] {S : System Y} {π : X → Y} {d : X → X → ℝ}

theorem vertical_div (hp : Continuous π) (ht : ∀ i x, π (T i x) = S i (π x))
    (hd : RelativeMetric T π d) (p q r : vertical T π) :
    p⁻¹*q = r ↔ ∀ x y, π x = π y →
      d (vx T π p x) (vx T π q y) = d x (vx T π r y) := by
  rw [inv_mul_eq_iff_eq_mul]
  constructor
  · rintro rfl x y he
    exact fiber_dist hp ht hd p.val (he.trans (r.property y).symm)
  intro h
  apply Subtype.ext
  apply ee
  funext y
  have he : π (vx T π p (vx T π r y)) = π (vx T π q y) :=
    (p.property _).trans ((r.property y).trans (q.property y).symm)
  have hh := h (vx T π r y) y (r.property y)
  rw [hd.self] at hh
  exact (of_not_not fun hn => (hd.pos _ _ he hn).ne' hh).symm

end Katznelson.Hull
end
