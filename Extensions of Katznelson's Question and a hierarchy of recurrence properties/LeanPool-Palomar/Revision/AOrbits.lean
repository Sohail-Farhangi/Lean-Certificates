module
public import Revision.AAction
public import Mathlib.Topology.UrysohnsLemma

/-! Compact orbits can be distinguished with bounded continuous invariant tests. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace

structure Move (K W : Type) [Group K] [TopologicalSpace K] [TopologicalSpace W] where
  act : K → W → W
  one : ∀ w, act 1 w = w
  mul : ∀ g h w, act (g*h) w = act g (act h w)
  ct : Continuous (fun p : K × W => act p.1 p.2)

variable {K W : Type} [Group K] [TopologicalSpace K] [CompactSpace K] [TopologicalSpace W]
   [T2Space W] [NormalSpace W]

namespace Move
variable (R : Move K W)
def tests := {f : C(W,ℝ) | (∀ w, ‖f w‖ ≤ 1) ∧ ∀ g w, f (R.act g w) = f w}

theorem separate {w v : W} (hv : ¬ ∃ g, R.act g w = v) :
    ∃ f ∈ R.tests, f w ≠ f v := by
  let O := Set.range (fun g => R.act g w)
  have hc : IsClosed O :=
    (isCompact_range (R.ct.comp (continuous_id.prodMk (continuous_const (y:=w))))).isClosed
  have hd : Disjoint O {v} := Set.disjoint_singleton_right.mpr hv
  obtain ⟨f,hf,hv',hl⟩ := exists_continuous_zero_one_of_isClosed hc isClosed_singleton hd
  let F : C(W,C(K,ℝ)) := (⟨fun p => f (R.act p.2 p.1),
    f.continuous.comp (R.ct.comp continuous_swap)⟩ : C(W × K,ℝ)).curry
  have he (g : K) (x : W) : ‖F (R.act g x)‖ ≤ ‖F x‖ := by
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro a
    change ‖f (R.act a (R.act g x))‖ ≤ _
    rw [← R.mul]
    exact (F x).norm_coe_le_norm (a*g)
  refine ⟨⟨fun x => ‖F x‖,F.continuous.norm⟩,⟨fun x => ?_,fun g x => ?_⟩,?_⟩
  · change ‖‖F x‖‖ ≤ 1
    rw [norm_norm]
    apply (ContinuousMap.norm_le _ zero_le_one).mpr
    intro a
    change ‖f (R.act a x)‖ ≤ 1
    rw [Real.norm_eq_abs,abs_of_nonneg (hl _).1]
    exact (hl _).2
  · refine le_antisymm (he _ _) ?_
    have hh := he g⁻¹ (R.act g x)
    rwa [← R.mul,inv_mul_cancel,R.one] at hh
  · have hw : F w = 0 := ContinuousMap.ext fun g => hf (Set.mem_range_self g)
    change ‖F w‖ ≠ ‖F v‖
    rw [hw,norm_zero]
    intro h
    have hi := congrArg (fun q : C(K,ℝ) => q 1) (norm_eq_zero.mp h.symm)
    change f (R.act 1 v) = 0 at hi
    have h' : f v = 1 := hv' (Set.mem_singleton _)
    rw [R.one,h'] at hi
    exact one_ne_zero hi
end Move

end Katznelson.Lifting.Averaging
end
