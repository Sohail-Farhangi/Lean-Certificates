module
public import Revision.TheoremB

/-! Choosing a loaded limit inside any prescribed open condition. -/
@[expose] public section
noncomputable section
namespace Katznelson.Stack.Clock
open Set TopologicalSpace Filter Topology Function
open Hull Hull.Motion CentralShift DualGraph Drive
open scoped Matrix.Norms.L2Operator Tower.Chain

variable {n : ℕ}

theorem select {i : Fin n} (hi : i.val+1 = n) (d : Token)
    {ψ : Motion (X n)} (hψ : Tri ψ 0) {P : State n → Prop}
    (hP : ∀ᶠ x in 𝓝 (chart ψ), P x) :
    ∃ c : State n, Loaded c ∧ c.2 (i,d) = J i d ∧ P c := by
  let A := {c : State n | Loaded c ∧ c.2 (i,d) = J i d}
  have h : ∀ᶠ c in genericF n, ∀ j : Fin n, j.val+1 = n → c.2 (j,stop) = J j stop :=
    eventually_countable_forall.mpr fun j =>
      eventually_countable_forall.mpr fun hj => final_fixed hj stop
  have ha : A ∈ genericF n := by
    change ∀ᶠ c in genericF n, c ∈ A
    filter_upwards [triangular n,all_tests n,law n,demands n,h,final_fixed hi d]
      with c hc ht hl hh hf he
    exact ⟨⟨rank hc,strict hc ht,hl,hh,hf⟩,he⟩
  have hd : Dense (((↑) : Space n → State n) ⁻¹' A) := dense_of_mem_residual ha
  let y : Space n := ⟨chart ψ,subset_closure ⟨ψ,hψ,rfl⟩⟩
  have H : ∀ᶠ z in 𝓝 y, P z.val := (continuous_subtype_val.tendsto y).eventually hP
  obtain ⟨c,hc,ha'⟩ := mem_closure_iff_nhds.mp (hd y) _ H
  exact ⟨c.val,ha'.1,ha'.2,hc⟩

end Katznelson.Stack.Clock
end
