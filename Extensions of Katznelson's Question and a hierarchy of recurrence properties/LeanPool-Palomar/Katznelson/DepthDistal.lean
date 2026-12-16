module
public import Katznelson.StreamGaps

@[expose] public section
noncomputable section
namespace Katznelson.Steps
open Function Set Filter Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {Γ : Subgroup G} {i : ℕ} {x y z : G ⧸ Γ}
variable {u v : Joint Γ} {α : UnitAddCircle} {g : G} {p : Joint Γ → Joint Γ}

theorem fst_deeper (hp : p ∈ Env (joint g α)) (he : p u = p v)
    (i : ℕ) : Rel Γ i u.1 v.1 := by
  induction i with
  | zero => exact base u.1 v.1
  | succ i ih =>
    have hh : Linked Γ (i+1) (((p u).1,(p v).1),(u.1,v.1)) := by
      let f := fun q : Joint Γ → Joint Γ => (((q u).1,(q v).1),(u.1,v.1))
      have hf : Continuous f := by unfold f; fun_prop
      refine closure_minimal (t := f ⁻¹' {p | Linked Γ (i+1) p}) ?_
        ((closed_linked _ _).preimage hf) hp
      rintro _ ⟨n,rfl⟩
      have h := (ih.smul (g^(n+1))).linked (g^(n+1))⁻¹
      simp only [inv_smul_smul] at h
      simpa only [mem_preimage,mem_ofPred,f,run_fst] using h
    rw [he] at hh
    exact hh.diagonal

omit [IsTopologicalGroup G] in
theorem snd_equal (hp : p ∈ Env (joint g α)) (he : p u = p v)
    (i : ℕ) : v.2 i = u.2 i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have hm : Match i u.2 v.2 := ih
    have hh : (p v).2 i - (p u).2 i = v.2 i - u.2 i := by
      let f := fun q : Joint Γ → Joint Γ => (q v).2 i - (q u).2 i
      have hf : Continuous f := by unfold f; fun_prop
      refine closure_minimal (t := f ⁻¹' {v.2 i - u.2 i}) ?_
        (isClosed_singleton.preimage hf) hp
      rintro _ ⟨n,rfl⟩
      change ((joint g α)^[n+1] v).2 i - ((joint g α)^[n+1] u).2 i = _
      rw [run_stream,run_stream,hm.stays]
    rw [he,sub_self] at hh
    exact sub_eq_zero.mp hh.symm

end Katznelson.Steps
end
