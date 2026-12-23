module
public import Witness.Generation
public import Witness.Strong
/-! The WOT identity forces fixed vectors to be even in the fiber. -/
@[expose] public section
noncomputable section
namespace Witness
open Filter
open scoped InnerProductSpace Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {S : Set ℕ} {U : Rep H} {V : H ≃ₗᵢ[ℂ] H} {x : H}

theorem average_fixed (h : U step x = x) : average U x = x := by
  have e : U step⁻¹ x = x := by
    calc
      _ = U step⁻¹ (U step x) := congrArg _ h.symm
      _ = U (step⁻¹ * step) x := by rw [map_mul]; rfl
      _ = x := by rw [inv_mul_cancel,map_one]; rfl
  rw [average,h,e,smul_add,← add_smul,← add_smul]
  norm_num

theorem Equation14.fixed (h : Equation14 U V S) (hs : UnboundedTimes S)
    (hx : U step x = x) : V x = x := by
  have _ := hs.neBot
  apply ext_inner_left ℂ
  intro y
  have ht := h y x
  rw [average_fixed hx] at ht
  apply tendsto_nhds_unique ht
  refine tendsto_const_nhds.congr' ?_
  refine mem_of_superset (inter_mem_inf (univ_mem (f := cofinite))
    (mem_principal_self (atTime '' S))) ?_
  rintro _ ⟨_,n,_,rfl⟩
  have hu : U step x = (1 : ℂ) • x := by rwa [one_smul]
  simp only [Set.mem_ofPred_eq,powers_scalar hu,one_pow,one_smul]
end Witness
