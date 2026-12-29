module
public import Covers.ObservedDelta
public import Revision.XSPhase

/-! The exact observed windows of Section 21; r = i+1 throughout. -/
@[expose] public section
noncomputable section
namespace Katznelson.ZeroCase.Clock
open Set Filter Topology Function MeasureTheory TopologicalSpace Spin
open Sampler ShortCover Window NilBohr NilBohr.Alweiss NilBohr.Arithmetic
open Lifting.Averaging

variable {X : Set Ω} (C : Record X) (p : C(Spin,Spin)) (M : Margin)


theorem subadd (v w : ℤ) : delta C p (v+w) ≤ delta C p v + delta C p w := by
  obtain ⟨x,hx,he⟩ := (observable_max C p (v+w)).1
  rw [he,add_comm (delta C p v)]
  apply (dist_triangle _ (p (x v)) _).trans
  have h := (observable_max C p v).2 x hx 0
  rw [zero_add] at h
  exact add_le_add ((observable_max C p w).2 x hx v) h

def V : Times := fun i => {v | (i:ℤ)+1 ≤ v ∧ delta C p v < M.δ * err (i+3)}

theorem fifth_window {v : ℤ} (hv : v ∈ V C p M 0) : (5+v).toNat ∈ times C p M := by
  rw [revised_set]
  obtain ⟨hl,hd⟩ := hv
  refine ⟨by omega,?_⟩
  rw [show (((5+v).toNat:ℤ)-5) = v by omega]
  norm_num [err] at hd
  linarith [M.dpos]

end Katznelson.ZeroCase.Clock
end
