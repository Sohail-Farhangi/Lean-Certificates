module
public import Revision.Scheme
public import Revision.Reversal

/-! Bi-invariant metrics; conjugating both entries costs no error. -/
@[expose] public section
noncomputable section
namespace Katznelson.Drive
open Finset
open scoped Tower.Chain
open Set TopologicalSpace Filter Topology
open scoped Matrix.Norms.L2Operator
open CentralShift

class TwoSided (G : Type) [Group G] [MetricSpace G] : Prop where
  l : ∀ (a b c : G), dist (a*b) (a*c) = dist b c
  r : ∀ (a b c : G), dist (b*a) (c*a) = dist b c

instance suTwo {q : ℕ} : TwoSided (SU q) := ⟨left,right⟩

instance prodTwo {G H : Type} [Group G] [Group H] [MetricSpace G] [MetricSpace H]
    [TwoSided G] [TwoSided H] : TwoSided (G × H) := by
  constructor <;> intros <;>
    simp only [Prod.dist_eq,Prod.fst_mul,Prod.snd_mul,TwoSided.l,TwoSided.r]

namespace TwoSided
variable {G : Type} [Group G] [MetricSpace G] [TwoSided G]

theorem pair (a b x y : G) : dist (a*b) (x*y) ≤ dist a x + dist b y := by
  simpa only [r,l] using dist_triangle (a*b) (x*b) (x*y)

theorem quot (a b u v : G) :
    dist (a*u*(b*v)⁻¹) (a*b⁻¹) = dist u v := by
  rw [← r (b*v) (a*u*(b*v)⁻¹),inv_mul_cancel_right,mul_assoc,inv_mul_cancel_left,l]

theorem rotated (a c u v : G) (h : c*a = a*c) :
    dist (a*u*(a*v)⁻¹) c = dist u (c*v) := by
  rw [← r (a*v) (a*u*(a*v)⁻¹),inv_mul_cancel_right,← mul_assoc c,h,mul_assoc a c,l]

end TwoSided

end Katznelson.Drive
end
