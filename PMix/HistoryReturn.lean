module

public import PMix.HistoryStates
public import PMix.HistoryLink

/-! # Adjacent limiting cells give actual returns -/
@[expose] public section
noncomputable section
namespace PMix.Reversal.Atlas
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.L.m} {δ : ℝ} {D : Settings U.family.A}

namespace Admitted
variable (A : U.Admitted ω D δ)

theorem returns {u v : U.states ω} (h : U.Link u.val v.val) :
    Zip.Return (A.layout u).board (A.layout v).board u.val.2.1 := by
  have hp := (A.ratio u).1
  refine ⟨hp,U.path [u.val.2.2],U.path_walk _,?_⟩
  rw [U.path_matrix,show multiply U.family.A [u.val.2.2] =
    U.family.A u.val.2.2 by simp [multiply]]
  refine ⟨h.1,?_⟩
  change (u.val.2.1)⁻¹ • v.val.1.2 = u.val.1.2 ᵥ* U.family.A u.val.2.2
  rw [h.2,inv_smul_smul₀ hp.ne']

end Admitted
end PMix.Reversal.Atlas
