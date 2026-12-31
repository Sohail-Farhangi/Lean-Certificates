module

public import PMix.HistoryCell

/-! # A closed local rule for parameter histories -/
@[expose] public section
noncomputable section
namespace PMix.Reversal.Atlas
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} (U : Atlas n) (ω : ℕ → Fin U.L.m) {δ : ℝ} {D : Settings U.family.A}

def Link (u v : U.Cell) : Prop :=
  u.1.1 = U.family.A u.2.2 *ᵥ (u.2.1 • v.1.1) ∧
  v.1.2 = u.2.1 • (u.1.2 ᵥ* U.family.A u.2.2)

theorem link_closed : IsClosed {z : U.Cell × U.Cell | U.Link z.1 z.2} := by
  have hc : Continuous U.family.A := continuous_of_discreteTopology
  unfold Link
  rw [ofPred_and]
  apply IsClosed.inter
  · apply isClosed_eq
    · fun_prop
    unfold mulVec dotProduct
    fun_prop
  apply isClosed_eq
  · fun_prop
  unfold vecMul dotProduct
  fun_prop

theorem cell_link (reg : Regular D δ U.family.initialHeight ω) (b : ℕ) :
    U.Link (U.cell ω b) (U.cell ω (b+1)) := by
  have he := U.step_matrix ω reg b 1
  have hs : 0 < U.shrinkAt ω b 1 :=
    div_pos (reg.at_height b).pos (reg.at_height _).pos
  have hm : multiply U.family.A (segment ω b 1) = U.family.A (ω b) := by
    simp [Window.segment,word,multiply]
  rw [hm] at he
  refine ⟨he.1,?_⟩
  change U.rAt ω (b+1) = U.shrinkAt ω b 1 • (U.rAt ω b ᵥ* U.family.A (ω b))
  rw [← he.2,smul_inv_smul₀ hs.ne']

end PMix.Reversal.Atlas
