module
public import Revision.XI2Join
public import Revision.XI2Measure
public import Revision.XRHeight

/-! Reading finite ranks and transfinite towers directly in terms of factors, compact models and generated joins. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal

/-- A tower over actual factors. Limit-stage sigma algebras are generated
by directed earlier levels modulo null sets, not assumed to be their union. -/
inductive JoinedTower : Process → Prop where
  | point {Z : Process} (hz : Subsingleton Z.Y) : JoinedTower Z
  | step {Z Y : Process} (h : JoinedTower Z) (hz : Z.Ergodic) (q : Levels.Factor Y Z)
      (s : BasedStep (Y:=Y) (Z:=Z) q.π) : JoinedTower Y
  | limit {Y : Process} {I : Type} [Countable I] [Nonempty I] (X : I → Process)
      (h : ∀ i, JoinedTower (X i)) (p : ∀ i, Levels.Factor Y (X i))
      (d : Directed (· ⊆ ·) (Levels.Events p)) (s : Levels.Spans p) : JoinedTower Y

theorem JoinedTower.skew {Y : Process} (h : JoinedTower Y) : SkewTower Y := by
  induction h with
  | point hz => exact .point hz
  | step _ hz q s ih =>
    obtain ⟨K,m,c,g,t,M,b,ν,u,v,w,a,r,_⟩ := s
    exact .step ih hz ⟨K,m,c,g,t,M,b,ν,u,v,w,a,⟨r⟩⟩
  | limit X _ p d s ih => exact .limit X ih (Levels.join_approx p d s)

def FiniteRank (n : ℕ) (Y : Process) := ∃ m ≤ n, OverHeight m Y

theorem FiniteRank.skew {n : ℕ} {Y : Process} (h : FiniteRank n Y) : SkewRank n Y :=
  let ⟨m,e,hm⟩ := h
  ⟨m,e,hm.skew⟩

theorem self_mix {P : Process → Prop} {Y : Process} (h : P Y) : Mixture P Y := by
  let p : Chart Y Y := ⟨id,measurable_id,fun _ => Eventually.of_forall (fun _ => rfl)⟩
  refine ⟨Unit, inferInstance, Measure.dirac (), inferInstance, fun _ => Y,
    fun _ => p, Eventually.of_forall (fun _ => h),fun A _ => ?_⟩
  exact ⟨aemeasurable_const,by simp [p]⟩


end Katznelson.Lifting
end
