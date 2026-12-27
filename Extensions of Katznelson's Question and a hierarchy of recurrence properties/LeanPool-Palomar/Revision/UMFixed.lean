module
public import Revision.UMReduce

/-! Fixity of the full compact matrix quotient, including disconnected groups. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace RegisterAction
open scoped Pointwise
namespace Stability
open Curves NormedSpace
variable {A : Register} {K E : Type} [Group K] [MetricSpace K] [NormedRing E]
    [NormedAlgebra ℝ E] [CompleteSpace E] [CompactSpace K] [IsTopologicalGroup K]
    (P : Pack A K) (ρ : Model K E)
variable [FiniteDimensional ℝ E]

variable [ProperSpace E]
include ρ
theorem matrix_fixed {p : Ultra} (hp : baseF p ≤ around)
    (ht : ∀ᶠ t in baseF p, Carries P P (A.changeRows t))
    {x : Array A K} (hx : x ∈ L P) : Fixes P p x := by
  obtain ⟨m,he,hm⟩ := ((returns x).frequently (near_exp P ρ) |>.and_eventually
    (eventually_gt_atTop (0:ℕ))).exists
  obtain ⟨v,hv,y,_,hy,hr⟩ := he ((L P).pow_mem hx m)
  obtain ⟨z,hz,hc,hr',hl⟩ := central_root P ρ hv hy m hm
  have hf := fix_of_lim P (hl.mono_left hp)
  have hs : (x*z⁻¹)^m ∈ P.H := by
    rw [(hc x).symm.inv_right.mul_pow,inv_pow]
    exact hr.trans hr'
  have hh := (L P).mul_mem hx ((L P).inv_mem hz)
  have hh' := torsion_fixed P ρ hp ht hh m hm hs
  simpa only [inv_mul_cancel_right] using fix_prod P ht hh hh' hf


end Stability

end RegisterAction

end Katznelson.Lifting
end
