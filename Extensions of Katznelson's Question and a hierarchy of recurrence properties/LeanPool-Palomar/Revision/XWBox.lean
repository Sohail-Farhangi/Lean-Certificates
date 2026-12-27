module
public import Revision.XWTorus
public import Revision.YRModulus
public import Katznelson.Equicontinuity

/-! Joint intersectivity gives pointwise simultaneous returns for every minimal equicontinuous system. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.Phase
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MeasureTheory

open Degree _root_.Katznelson.Lifting.Averaging.Positive
open _root_.Katznelson.Lifting.Averaging.RationalPart

theorem box {F : List Poly} (h : JointRoot F) (B : Box) :
    ∃ n, ∀ p ∈ F, p.eval n ∈ B.region := by
  classical
  let I := {p // p ∈ F.toFinset}
  let q : I → Poly := Subtype.val
  have hq : Across (values q) := by
    intro m hm
    obtain ⟨b,hb⟩ := multiple h (d:=m) (by omega)
    refine ⟨b,fun n i => ?_⟩
    have hh := hb (q i) (List.mem_toFinset.mp i.property) n
    rwa [along_eval,mul_comm,add_comm] at hh
  let a : (I → ℤ) →+ UnitAddTorus (I × Fin B.d) :=
    { toFun := fun v j => v j.1 • B.α j.2
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp [add_smul] }
  obtain ⟨n,hn⟩ := torus hq a Metric.isOpen_ball (Metric.mem_ball_self B.rad)
  have hv : ‖a (values q n)‖ < B.ε := by simpa [Metric.mem_ball] using hn
  exact ⟨n,fun p hp j => lt_of_le_of_lt
    (norm_le_pi_norm (a (values q n)) (⟨p,List.mem_toFinset.mpr hp⟩,j)) hv⟩

theorem equicontinuous {F : List Poly} (h : JointRoot F)
    {Y : Type} [MetricSpace Y] [CompactSpace Y] (S : System Y)
    (hm : S.Minimal) (he : Equicontinuous S.run)
    {U : Set Y} (hu : IsOpen U) {x : Y} (hx : x ∈ U) :
    ∃ n, ∀ p ∈ F, S (p.eval n) x ∈ U := by
  obtain ⟨B,hB⟩ := Paper.neighborhoods hm he x hu hx
  obtain ⟨n,hn⟩ := box h B
  exact ⟨n,fun p hp => hB (hn p hp)⟩


end Katznelson.Lifting.Averaging.Phase
end
