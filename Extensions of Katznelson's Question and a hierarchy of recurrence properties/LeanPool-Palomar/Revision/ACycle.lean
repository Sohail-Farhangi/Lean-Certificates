module
public import Revision.Distal
public import Revision.AHits

/-! The modulus test is itself a minimal distal system. Singleton returns give common roots, not separate roots. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
namespace Positive
open Drive
variable (m : ℕ) [TopologicalSpace (ZMod m)] [DiscreteTopology (ZMod m)]

def cycle : System (ZMod m) where
  run n x := n + x
  zero x := by simp
  add i j x := by simp [add_assoc]
  cont _ := continuous_of_discreteTopology

theorem cycle_minimal : (cycle m).Minimal := by
  intro x U _ hn
  obtain ⟨y,hy⟩ := hn
  obtain ⟨n,hn⟩ := ZMod.intCast_surjective (y - x)
  exact ⟨n,by change (n:ZMod m) + x ∈ U; rwa [hn,sub_add_cancel]⟩

theorem cycle_distal : Distal (cycle m) := by
  intro x y z h
  rw [(isClosed_discrete _).closure_eq] at h
  obtain ⟨n,hn⟩ := h
  exact add_left_cancel ((congrArg Prod.fst hn).trans (congrArg Prod.snd hn).symm :
    (n:ZMod m) + x = (n:ZMod m) + y)

theorem cycle_mod (x : ZMod m) (hx : x ∈ ({0} : Set (ZMod m))) (t : ℤ)
    (h : cycle m t x ∈ ({0} : Set (ZMod m))) : (m:ℤ) ∣ t := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd t m).mp
  change x = 0 at hx
  change (t:ZMod m) + x = 0 at h
  rwa [hx,add_zero] at h
end Positive

end Katznelson.Lifting.Averaging
end
