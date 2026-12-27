module
public import Revision.UMLog

/-! Every limiting direction of small logarithms belongs to the tangent space. -/
@[expose] public section
noncomputable section
namespace Katznelson.Expressions
open Finset
open Set Filter Topology Function NilBohr NilBohr.Alweiss Witness


namespace Curves
open NormedSpace
variable {E : Type} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E]

namespace MatrixSet
variable (B : MatrixSet E)

theorem neg {v : E} (hv : exp v ∈ B.S) : exp (-v) ∈ B.S := by
  let +nondep : NormedAlgebra ℚ E := NormedAlgebra.restrictScalars ℚ ℝ E
  obtain ⟨x,hx,he⟩ := B.inv _ hv
  have he' : exp v * exp (-v) = 1 := by
    rw [← exp_add_of_commute (Commute.refl v).neg_right,add_neg_cancel,exp_zero]
  rw [show exp (-v) = x from by
    calc
      exp (-v) = x * exp v * exp (-v) := by rw [he,one_mul]
      _ = x := by rw [mul_assoc,he',mul_one]]
  exact hx

theorem tangent_of {v : E} (hv : ∀ t : ℝ, 0 ≤ t → exp (t • v) ∈ B.S) :
    v ∈ B.tangent := by
  intro t
  rcases le_total 0 t with h|h
  · exact hv _ h
  simpa only [neg_smul,neg_neg] using B.neg (hv (-t) (neg_nonneg.mpr h))

theorem direction {v : E} {x : ℕ → E} (hx : ∀ i, x i ≠ 0) (hz : Tendsto x atTop (𝓝 0))
    (he : ∀ i, exp (x i) ∈ B.S)
    (hv : Tendsto (fun i => ‖x i‖⁻¹ • x i) atTop (𝓝 v)) :
    v ∈ B.tangent := by
  let +nondep : NormedAlgebra ℚ E := NormedAlgebra.restrictScalars ℚ ℝ E
  apply B.tangent_of
  intro t ht
  let n := fun i => ⌊t/‖x i‖⌋₊
  have hpos i := norm_pos_iff.mpr (hx i)
  have hu : Tendsto (fun i => (n i : ℝ) * ‖x i‖) atTop (𝓝 t) := by
    have hn : Tendsto (fun i => t-‖x i‖) atTop (𝓝 t) := by
      simpa only [norm_zero,sub_zero] using (tendsto_const_nhds (x:=t)).sub hz.norm
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hn tendsto_const_nhds ?_ ?_
    · intro i
      have he' : t < (n i+1:ℝ)*‖x i‖ :=
        (div_lt_iff₀ (hpos i)).mp (Nat.lt_floor_add_one _)
      linarith
    intro i
    exact (le_div_iff₀ (hpos i)).mp (Nat.floor_le (div_nonneg ht (hpos i).le))
  apply B.closed.mem_of_tendsto ((hu.smul hv).exp)
  apply Eventually.of_forall
  intro i
  rw [mul_smul,smul_inv_smul₀ (hpos i).ne',Nat.cast_smul_eq_nsmul,exp_nsmul]
  exact B.power (he i) _

variable [ProperSpace E]

theorem transverse {W : Submodule ℝ E} (hd : Disjoint B.tangent W)
    (hc : IsClosed (W : Set E)) :
    ∀ᶠ x : E in 𝓝 0, x ∈ W → exp x ∈ B.S → x = 0 := by
  by_contra h
  have hn (n : ℕ) : ∃ x : E, dist x 0 < 1/((n:ℝ)+1) ∧ x ∈ W ∧ exp x ∈ B.S ∧ x ≠ 0 := by
    by_contra! no
    apply h
    filter_upwards [Metric.ball_mem_nhds (0:E) (show (0:ℝ) < 1/((n:ℝ)+1) by positivity)]
      with x hx
    exact no x hx
  choose x hdist he using hn
  have hz : Tendsto x atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    exact (tendsto_one_div_add_atTop_nhds_zero_nat.eventually
      (gt_mem_nhds hε)).mono fun i hi => (hdist i).trans hi
  have hh (i : ℕ) : ‖x i‖⁻¹ • x i ∈ Metric.sphere (0:E) 1 := by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg
      (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr (he i).2.2)]
  obtain ⟨v,hv,φ,hφ,ht⟩ := (isCompact_sphere (0:E) 1).tendsto_subseq hh
  have ht' : v ∈ B.tangent := B.direction (x:=x ∘ φ) (fun i => (he (φ i)).2.2)
    (hz.comp hφ.tendsto_atTop) (fun i => (he (φ i)).2.1) ht
  have hw : v ∈ W := hc.mem_of_tendsto ht
    (Eventually.of_forall fun i => W.smul_mem _ (he (φ i)).1)
  have h0 := Submodule.disjoint_def.mp hd v ht' hw
  simp [h0] at hv

end MatrixSet


theorem factor_chart (P : E →L[ℝ] E) :
    HasStrictFDerivAt (fun v => exp (P v) * exp (v - P v)) (1 : E →L[ℝ] E) 0 := by
  have h (Q : E →L[ℝ] E) : HasStrictFDerivAt (fun v => exp (Q v)) Q 0 := by
    have he : HasStrictFDerivAt exp (1 : E →L[ℝ] E) (Q 0) := by
      rw [map_zero]; exact hasStrictFDerivAt_exp_zero
    have hc := he.comp 0 Q.hasStrictFDerivAt
    exact hc
  simpa using! (h P).mul' (h (1-P))

namespace MatrixSet
variable (B : MatrixSet E) [FiniteDimensional ℝ E] [ProperSpace E]

theorem local_log : ∀ᶠ y in 𝓝 (1:E), y ∈ B.S → ln y ∈ B.tangent := by
  let +nondep : NormedAlgebra ℚ E := NormedAlgebra.restrictScalars ℚ ℝ E
  obtain ⟨W,hw⟩ := B.tangent.exists_isCompl
  let P := (B.tangent.projection W hw).toContinuousLinearMap
  let G := fun v => exp (P v) * exp (v-P v)
  have hd : HasStrictFDerivAt G ((simple (E:=E)) : E →L[ℝ] E) 0 := factor_chart P
  have he : Filter.map G (𝓝 0) = 𝓝 1 := by
    rw [hd.map_nhds_eq_of_equiv]; simp [G]
  rw [← he,Filter.eventually_map]
  have hp : Tendsto P (𝓝 0) (𝓝 0) := P.continuous.tendsto' _ _ (map_zero P)
  have hs : Tendsto (fun x => x - P x) (𝓝 0) (𝓝 0) := by
    simpa using (show Tendsto (fun x : E => x) (𝓝 0) (𝓝 0) from tendsto_id).sub hp
  filter_upwards [hp.eventually ln_exp,hs.eventually
    (B.transverse hw.disjoint W.closed_of_finiteDimensional)]
    with x hx ht h
  have hm : P x ∈ B.tangent := Submodule.projection_apply_mem hw x
  have hy : exp (P x) ∈ B.S := by simpa using hm (1:ℝ)
  have hneg := B.neg hy
  have hx' := B.mul hneg h
  unfold G at hx'
  rw [← mul_assoc,← exp_add_of_commute (Commute.refl (P x)).neg_left,
    neg_add_cancel,exp_zero,one_mul] at hx'
  have hz : x - P x = 0 := ht (Submodule.sub_projection_mem hw x) hx'
  unfold G
  rwa [hz,exp_zero,mul_one,hx]
end MatrixSet

end Curves

end Katznelson.Expressions
end
