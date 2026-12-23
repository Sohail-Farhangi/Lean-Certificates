module
public import Witness.Operator
/-! Consequences of the full weak limit, including Hilbert-space
generation (not merely generation of the sigma-field). -/
@[expose] public section
noncomputable section
namespace Witness
open Filter MeasureTheory Mixing
open scoped InnerProductSpace Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S : Set ℕ} {U : Rep H} {V : H ≃ₗᵢ[ℂ] H} {p : Ultrafilter ZZ}

theorem atTime_inj : Function.Injective atTime :=
  fun _ _ e => Int.ofNat_inj.mp (Multiplicative.ofAdd.injective e)

theorem UnboundedTimes.neBot (h : UnboundedTimes S) : (times S).NeBot := by
  have hS : S.Infinite := by
    intro hf
    obtain ⟨N,hN⟩ := hf.bddAbove
    obtain ⟨n,hn,hg⟩ := h.2 N
    exact hg.not_ge (hN hn)
  have hi := hS.image atTime_inj.injOn
  refine inf_principal_neBot_iff.mpr ?_
  intro B hB
  by_contra h'
  have sub : atTime '' S ⊆ Bᶜ := fun n hn h => h' ⟨n,h,hn⟩
  exact hi ((mem_cofinite.mp hB).subset sub)

theorem Equation14.identify (h : Equation14 U V S) (hp : (p : Filter ZZ) ≤ times S)
    (y : H) : ultrafilterOperator U p y = V (average U y) := by
  apply ext_inner_left ℂ
  intro x
  exact tendsto_nhds_unique (tendsto_ultrafilterOperator_coeff U p x y) ((h x y).mono_left hp)

theorem Equation14.injective (h : Equation14 U V S) (hp : (p : Filter ZZ) ≤ times S) :
    Function.Injective (ultrafilterOperator U p) := by
  intro x y hxy
  rw [h.identify hp,h.identify hp] at hxy
  exact average_injective U (V.injective hxy)

theorem Equation14.generated (h : Equation14 U V S)
    (hp : p ∈ freeUltrafilters ZZ) (hs : atTime '' S ∈ p) :
    IsUGenerated U {p} := by
  rw [isUGenerated_iff,Submodule.eq_bot_iff]
  intro x hx
  have hi := h.injective (p := p) (le_inf hp (le_principal_iff.mpr hs))
  simp only [mixingSubspace,Submodule.mem_iInf,LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe] at hx
  exact hi ((hx ⟨p,rfl⟩).trans (map_zero _).symm)

theorem Equation14.disjoint (h : Equation14 U V S) (hs : UnboundedTimes S)
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (W : Rep K) (hw : IsStronglyMixing W) : SpectrallyDisjoint U W := by
  have _ := hs.neBot
  let q := Ultrafilter.of (times S)
  have hq : (q : Filter ZZ) ≤ times S := Ultrafilter.of_le _
  exact spectrallyDisjoint_of_ultrafilterOperator_injective U W q (h.injective hq)
    ((isStronglyMixing_iff_isUMixing_free W).mp hw q (hq.trans inf_le_left))

end Witness
