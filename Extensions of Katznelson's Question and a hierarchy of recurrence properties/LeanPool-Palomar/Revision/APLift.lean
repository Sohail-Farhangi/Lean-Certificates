module
public import Revision.APModel

/-! Simultaneous lifting across one polynomial differencing step, including variable Hilbert spaces. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Weight
variable {ι : Type} [Fintype ι] {E : ι → Type} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℝ (E i)] {V : Times} (x : ∀ i, ℤ → E i) (L : ∀ i, E i)

def Matched (V : Times) :=
  ∀ r : ℕ, ∀ ε : ℝ, 0 < ε → ∃ α : Weight, α.On (V r) ∧ ∀ i, dist (α.avg (x i)) (L i) < ε

theorem lift_comparison (hv : Windows V) (m : ι → Model V)
    (ho : ∀ i, Ordinary (x i) (L i))
    (step : ∀ s : Set ℤ, s.Finite → ∀ r : ℕ, ∀ δ : ℝ, 0 < δ →
      ∃ γ : Weight, γ.On (V r) ∧ ∀ i, fits γ (x i) (m i).orbit δ s) :
    Matched x L V := by
  intro r ε he
  let δ := ε/5
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨α,ha,hm⟩ := Model.together hv m hd (r+1)
  obtain ⟨N,hN⟩ := (eventually_all.mpr fun i => ho i δ hd).exists
  let β := block N
  obtain ⟨γ,hg,hf⟩ := step (α.positions ∪ (β.mix α).positions)
    ((Set.finite_range _).union (Set.finite_range _)) (r+1) (δ^2) (by positivity)
  refine ⟨γ.mix α,on_mix hv hg ha,fun i => ?_⟩
  exact (estimate α β γ (x i) (m i).orbit hd (hN i) (hm i).le
    (((m i).contract β α).trans (hm i).le) (hf i)).trans_lt (by unfold δ; linarith)

end Katznelson.Lifting.Averaging
end
