module
public import Revision.XTRank
public import Revision.XRTheoremB

/-! One family for each n: even arbitrary-point tests through rank n are insufficient for an open-set test at the next rank. -/
@[expose] public section
noncomputable section
namespace Katznelson.Drive
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Hull Stack
open scoped Tower.Chain Matrix.Norms.L2Operator
theorem strict_D {n : ℕ} (hn : 0 < n) : D (n+1) ⊂ D n := by
  obtain ⟨R,g,_,_,_,ht,hs,hr,hnr,_⟩ := Lifting.fullB hn
  refine ⟨down n,?_⟩
  intro h
  apply hnr
  have hR : R ∈ D n := by
    intro X _ _ _ T _ hp
    exact ht.recurrent hp
  exact h hR (Run g) ((Paper.minimal_iff _).mpr hs.1) hr.1


end Katznelson.Drive
end
