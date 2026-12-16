module
public import Katznelson.Angles

/-! Complex unit spheres, in ordinary finite coordinates. We use
the sup distance on this compact space; the defining equation is
the Euclidean one. -/
@[expose] public section
noncomputable section
namespace Katznelson
open Finset
abbrev UnitVector (ι : Type) [Fintype ι] := {z : ι → ℂ // ∑ i, ‖z i‖ ^ 2 = (1:ℝ)}
abbrev CS (d : ℕ) := UnitVector (Fin d)

namespace UnitVector
variable {ι : Type} [Fintype ι]

theorem bound (z : UnitVector ι) (i : ι) : ‖z.val i‖ ≤ 1 := by
  have h : ‖z.val i‖^2 ≤ 1 := by
    apply le_trans _ z.property.le
    exact single_le_sum (f := fun j => ‖z.val j‖^2)
      (fun _ _ => sq_nonneg _) (mem_univ i)
  nlinarith

instance compact (ι : Type) [Fintype ι] : CompactSpace (UnitVector ι) := by
  have hc : Continuous (fun x : ι → ℂ => ∑ i, ‖x i‖^2) :=
    continuous_finsetSum _ (fun i _ => (continuous_apply i).norm.pow 2)
  refine (isCompact_iff_compactSpace (s := {z : ι → ℂ | ∑ i, ‖z i‖ ^ 2 = (1:ℝ)})).mp ?_
  apply (isCompact_closedBall (0:ι → ℂ) 1).of_isClosed_subset
    (isClosed_eq hc continuous_const)
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
  exact bound ⟨x,hx⟩

def turn (a : Torus) (z : UnitVector ι) : UnitVector ι :=
  ⟨fun i => ch 1 a * z.val i,by simp [z.property]⟩

theorem coord (i : ι) : Continuous (fun x : UnitVector ι => x.val i) :=
  (continuous_apply i).comp continuous_subtype_val

theorem turn_cont {X : Type} [TopologicalSpace X] {a : X → Torus} {z : X → UnitVector ι}
    (ha : Continuous a) (hz : Continuous z) :
    Continuous (fun x => turn (a x) (z x)) :=
  (continuous_pi fun i => ((ch_cont _).comp ha).mul ((coord i).comp hz)).subtype_mk _

theorem turn_add (a b : Torus) (z : UnitVector ι) :
    turn (a+b) z = turn a (turn b z) := by
  apply Subtype.ext
  funext i
  simp [turn,ch_add',mul_assoc]

@[simp] theorem turn_zero (z : UnitVector ι) : turn 0 z = z := by
  apply Subtype.ext
  funext i
  simp [turn]

def axis {d : ℕ} (hd : 0 < d) : CS d := by
  refine ⟨fun i => if i.val = 0 then 1 else 0,?_⟩
  cases d with
  | zero => omega
  | succ n => simp [Fin.sum_univ_succ]

end UnitVector
end Katznelson
end
