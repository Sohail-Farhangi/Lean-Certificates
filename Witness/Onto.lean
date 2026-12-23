module
public import Witness.Singular
/-! The p-limit is onto, not merely dense. This is a quantitative
version of the Hilbert-space generation conclusion. -/
@[expose] public section
noncomputable section
namespace Witness
open MeasureTheory Filter Mixing
open scoped NNReal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {U : Rep H} {p : Ultrafilter ZZ}

/-- The elementary lower bound gives closed range. Normality of the
integer-action p-limit, via isUGenerated_iff, gives density. -/
theorem onto_of_lower (h : ∀ x, ‖x‖ ≤ 4 * ‖ultrafilterOperator U p x‖) :
    Function.Bijective (ultrafilterOperator U p) := by
  let A := ultrafilterOperator U p
  have ha : AntilipschitzWith 4 A := by
    apply AntilipschitzWith.of_le_mul_dist
    intro x y
    rw [dist_eq_norm,dist_eq_norm,← map_sub]
    simpa only [NNReal.coe_ofNat] using h (x-y)
  have hc : IsClosed (A.range : Set H) := ha.isClosed_range A.uniformContinuous
  have hd : IsUGenerated U {p} := by
    rw [isUGenerated_iff,Submodule.eq_bot_iff]
    intro x hx
    simp only [mixingSubspace,Submodule.mem_iInf,LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe] at hx
    exact ha.injective ((hx ⟨p,rfl⟩).trans (map_zero A).symm)
  have sub : (⋃ q : ({p} : Set (Ultrafilter ZZ)),
      ((ultrafilterOperator U q).range : Set H)) ⊆ (A.range : Set H) := by
    intro x hx
    obtain ⟨⟨q,hq⟩,hq'⟩ := Set.mem_iUnion.mp hx
    obtain rfl : q = p := hq
    exact hq'
  have hle := (Submodule.span ℂ _).topologicalClosure_minimal
    (Submodule.span_le.mpr sub) hc
  unfold IsUGenerated at hd
  rw [hd] at hle
  exact ⟨ha.injective,fun x => hle (Submodule.mem_top : x ∈ ⊤)⟩

def InverseBound (A : H →L[ℂ] H) : Prop :=
  ∃ B : H →L[ℂ] H, Function.LeftInverse B A ∧ Function.RightInverse B A ∧ ‖B‖ ≤ 4

theorem inverse_of_lower (h : ∀ x, ‖x‖ ≤ 4 * ‖ultrafilterOperator U p x‖) :
    InverseBound (ultrafilterOperator U p) := by
  obtain ⟨hi,hs⟩ := onto_of_lower h
  let A := ultrafilterOperator U p
  let e := ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr hs)
  refine ⟨e.symm.toContinuousLinearMap,e.symm_apply_apply,e.apply_symm_apply,?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  have he : ‖e.symm x‖ ≤ 4 * ‖e (e.symm x)‖ := h (e.symm x)
  rw [e.apply_symm_apply] at he
  exact he

variable {S : Set ℕ} {V : H ≃ₗᵢ[ℂ] H}

theorem Equation14.lower (h : Equation14 U V S) (hp : p ∈ freeUltrafilters ZZ)
    (hs : atTime '' S ∈ p) (x : H) :
    ‖x‖ ≤ 4 * ‖ultrafilterOperator U p x‖ := by
  rw [h.identify (p := p) (le_inf hp (le_principal_iff.mpr hs)),LinearIsometryEquiv.norm_map]
  linarith [average_lower U x]

theorem Equation14.inverses {X : Type*} [MeasurableSpace X] {T : System ZZ X}
    {F : Lp ℂ 2 T.measure ≃ₗᵢ[ℂ] Lp ℂ 2 T.measure}
    (h : Equation14 T.koopmanRep F S) (hp : p ∈ freeUltrafilters ZZ) (hs : atTime '' S ∈ p) :
    InverseBound (ultrafilterOperator T.koopmanRep p) ∧
    InverseBound (ultrafilterOperator T.koopmanZeroRep p) := by
  refine ⟨inverse_of_lower (h.lower hp hs),inverse_of_lower ?_⟩
  have hsub : Intertwines T.koopmanZeroRep T.koopmanRep (meanZero T.measure).subtypeL :=
    fun _ _ => rfl
  intro f
  have hb := h.lower hp hs ((meanZero T.measure).subtypeL f)
  rw [← hsub.ultrafilter] at hb
  exact hb

end Witness
