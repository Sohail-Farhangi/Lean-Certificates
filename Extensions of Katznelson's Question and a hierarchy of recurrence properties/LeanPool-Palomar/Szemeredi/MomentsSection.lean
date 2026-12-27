module

public import Szemeredi.MomentsGraph

@[expose] public section
noncomputable section
open MeasureTheory Filter Szemeredi.Backward
open scoped Topology RealInnerProductSpace
namespace Szemeredi.Moments

variable {Ω X : Type*} {Y L K : MeasurableSpace Ω} {m C : MeasurableSpace X}
  [mo : MeasurableSpace Ω] [mx : MeasurableSpace X]
  {μ : Measure Ω} {ν : Measure X} {x : Ω → X}


variable {S : Type*} {y : Ω → X}
  {R : S → X → X} {q : Ultrafilter S}

variable {hx : MeasurePreserving x μ ν} {hy : MeasurePreserving y μ ν}
  {hR : ∀ s, MeasurePreserving (R s) ν ν} {hY : Y ≤ mo} {hL : L ≤ mo}
  {hK : K ≤ mo} (G : Graph hx hy hR q hY hL hK)

/-! ## Recoverability of sections of a stationary observable

The square of the approximation error is expanded into scalar graph tests.
The input law need only be proper on the face under consideration. -/

namespace Graph

/-- The output variable is approximable by finite sums of fixed bounded face
tests times bounded tests of the other output nodes. -/
def OutputApprox (a : H μ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (n : ℕ) (B : ℝ) (e : Fin n → H ν) (t : Fin n → Test S μ),
      (∀ i, Bdd B (e i)) ∧ (∀ i, t i ∈ G.tests) ∧ (∀ i, (t i).bound ≤ B) ∧
      ‖a - ∑ i, weight (t i).obsBound (pull hy (e i))‖ < ε

variable [IsProbabilityMeasure μ]

theorem limit_dist {a : H μ} (ha : AEStronglyMeasurable[K] a μ)
    {n : ℕ} {B : ℝ} {e : Fin n → H ν} {t : Fin n → Test S μ}
    (he : ∀ i, Bdd B (e i)) (ht : ∀ i, t i ∈ G.tests) :
    Tendsto (fun s => ‖a - ∑ i, weight ((t i).oldBound s) (pull hx (U (hR s) (e i)))‖)
      q (𝓝 ‖a - ∑ i, weight (t i).obsBound (pull hy (e i))‖) := by
  let F (i : Fin n) (s : S) := weight ((t i).oldBound s) (pull hx (U (hR s) (e i)))
  let Z (i : Fin n) := weight (t i).obsBound (pull hy (e i))
  have h₁ : Tendsto (fun s => ⟪a, ∑ i, F i s⟫) q (𝓝 ⟪a, ∑ i, Z i⟫) := by
    simp only [inner_sum]
    exact tendsto_finsetSum _ (fun i _ => G.limit _ (ht i) _ ha _)
  have h₂ : Tendsto (fun s => ‖∑ i, F i s‖ ^ 2) q (𝓝 (‖∑ i, Z i‖ ^ 2)) := by
    simp only [← real_inner_self_eq_norm_sq, sum_inner, inner_sum]
    exact tendsto_finsetSum _ (fun i _ => tendsto_finsetSum _ (fun j _ =>
      G.limit_pair _ _ (ht j) (ht i) (he j) (e i)))
  have h : Tendsto (fun s => ‖a - ∑ i, F i s‖ ^ 2) q (𝓝 (‖a - ∑ i, Z i‖ ^ 2)) := by
    simp only [norm_sub_sq_real]
    exact (tendsto_const_nhds.sub (h₁.const_mul 2)).add h₂
  simpa only [Real.sqrt_sq (norm_nonneg _)] using h.sqrt

/-- Projecting a finite-time approximation against any bounded old weight on
the other nodes gives precisely a backward-recovery approximation. -/
theorem recover_section {hm : m ≤ mx} (hf : Fresh hx hm hY) {a : H μ}
    (ha : AEStronglyMeasurable[K] a μ) (hap : G.OutputApprox a)
    {b : H μ} (hb : AEStronglyMeasurable[Y] b μ) {A : ℝ} (hB : Bdd A b) :
    Recoverable (m := m) hR q (collapse hx (weight hB a)) := by
  intro ε hε
  have hA : 0 ≤ A := by
    obtain ⟨z, hz⟩ := (show ∀ᵐ z ∂μ, ‖b z‖ ≤ A from hB).exists
    exact (norm_nonneg _).trans hz
  have hδ : 0 < ε / (A + 1) := by positivity
  obtain ⟨n, B, e, t, he, ht, hb', herr⟩ := hap _ hδ
  let u (i : Fin n) (s : S) := weight hB ((t i).old s)
  let F (i : Fin n) (s : S) := weight ((t i).oldBound s) (pull hx (U (hR s) (e i)))
  let z (i : Fin n) (s : S) := collapse hx (weight hB (F i s))
  refine ⟨n, max B (A * B), e, fun i s => collapse hx (u i s), z,
    fun i => (he i).weaken (le_max_left _ _), ?_, ?_⟩
  · intro i s
    have h₀ : Product (u i s) b ((t i).old s) := weight_prod hB _
    have h₁ := prod_bdd h₀ hB (((t i).oldBound s).weaken (hb' i))
    have h₂ := prod_base h₀ hb (G.other _ (ht i) s)
    have h₃ : Product (F i s) ((t i).old s) (pull hx (U (hR s) (e i))) := weight_prod _ _
    exact ⟨collapse_base hx hf h₂, (collapse_bdd hx h₁).weaken (le_max_right _ _),
      collapse_prod hx (prod_assoc h₀ h₃ (weight_prod hB _)) h₁⟩
  · filter_upwards [(G.limit_dist ha he ht).eventually (gt_mem_nhds herr)] with s hs
    have h : ‖a - ∑ i, F i s‖ * (A + 1) < ε :=
      (lt_div_iff₀ (show 0 < A + 1 by positivity)).mp hs
    have hz : (∑ i, z i s) = collapse hx (weight hB (∑ i, F i s)) := by
      rw [map_sum, map_sum]
    rw [hz, ← map_sub, ← map_sub]
    refine (collapse_norm _ _).trans_lt ((weight_norm _ _).trans_lt ?_)
    linarith [norm_nonneg (a - ∑ i, F i s)]

/-- In particular, the section lies in the real recoverable factor on the face. -/
theorem section_factor [IsProbabilityMeasure ν] {hm : m ≤ mx} (hf : Fresh hx hm hY)
    {a : H μ} (ha : AEStronglyMeasurable[K] a μ) (hap : G.OutputApprox a)
    {b : H μ} (hb : AEStronglyMeasurable[Y] b μ) {A : ℝ} (hB : Bdd A b) :
    AEStronglyMeasurable[factor hR q hm] (collapse hx (weight hB a)) ν :=
  mem_lpMeas_iff_aestronglyMeasurable (𝕜 := ℝ) |>.mp
    ((recoverable_iff hR q hm _).mp (G.recover_section hf ha hap hb hB))

end Graph
end Szemeredi.Moments
