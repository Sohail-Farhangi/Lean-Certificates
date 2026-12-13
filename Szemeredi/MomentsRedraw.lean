module

public import Szemeredi.MomentsMeasurable
public import Szemeredi.Support

@[expose] public section
noncomputable section
open MeasureTheory Filter Szemeredi.Backward
open scoped Topology RealInnerProductSpace
namespace Szemeredi.Moments

variable {Ω X : Type*} {Y L K : MeasurableSpace Ω} {m C : MeasurableSpace X}
  [mo : MeasurableSpace Ω] [mx : MeasurableSpace X]
  {μ : Measure Ω} {ν : Measure X} {x : Ω → X}

/-! ## Redrawing in a singular coupling

The reference identity follows from equality on the recoverable σ-field
and agreement on the other nodes. The support-transfer theorem then applies
to a continuous scalar discrepancy of the paired local observations. -/

variable {Λ : Type*} [mΛ : MeasurableSpace Λ] {ρ : Measure Λ} {u v : Λ → Ω}

/-- Events read identically by two realizations, modulo null sets. -/
@[instance_reducible] def agreement (ρ : Measure Λ) (u v : Λ → Ω) : MeasurableSpace Ω where
  MeasurableSet' A := ∀ᵐ z ∂ρ, u z ∈ A ↔ v z ∈ A
  measurableSet_empty := Eventually.of_forall fun _ => Iff.rfl
  measurableSet_compl _ h := h.mono fun _ hz => not_congr hz
  measurableSet_iUnion f h := by
    filter_upwards [ae_all_iff.mpr h] with z hz
    simp only [Set.mem_iUnion, hz]

theorem agreement_pull (hu : MeasurePreserving u ρ μ) (hv : MeasurePreserving v ρ μ)
    (h : Y ≤ agreement ρ u v) {a : H μ} (ha : AEStronglyMeasurable[Y] a μ) :
    pull hu a = pull hv a := by
  have hcut : ∀ r : ℚ, ∀ᵐ z ∂ρ, (r : ℝ) < ha.mk a (u z) ↔ (r : ℝ) < ha.mk a (v z) :=
    fun r => h _ (ha.stronglyMeasurable_mk.measurable
      (measurableSet_Ioi (a := (r : ℝ))))
  apply Lp.ext
  filter_upwards [(pull_ae hu a).trans (hu.quasiMeasurePreserving.ae_eq_comp ha.ae_eq_mk),
    (pull_ae hv a).trans (hv.quasiMeasurePreserving.ae_eq_comp ha.ae_eq_mk),
    ae_all_iff.mpr hcut] with z h₁ h₂ h₃
  rw [h₁, h₂, Function.comp_apply, Function.comp_apply]
  by_contra he
  rcases lt_or_gt_of_ne he with hlt | hgt
  · obtain ⟨r, hr, hr'⟩ := exists_rat_btwn hlt
    exact hr.not_gt ((h₃ r).mpr hr')
  · obtain ⟨r, hr, hr'⟩ := exists_rat_btwn hgt
    exact hr.not_gt ((h₃ r).mp hr')


variable {S : Type*} {y : Ω → X}
  {R : S → X → X} {q : Ultrafilter S}

variable {hx : MeasurePreserving x μ ν} {hy : MeasurePreserving y μ ν}
  {hR : ∀ s, MeasurePreserving (R s) ν ν} {hY : Y ≤ mo} {hL : L ≤ mo}
  {hK : K ≤ mo} (G : Graph hx hy hR q hY hL hK)

namespace Graph

/-- On a reference graph one may resample the node over its recoverable
factor while fixing the other nodes. -/
theorem reference_redraw [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {hm : m ≤ mx} (hf : Fresh hx hm hY)
    {a : H μ} (ha : AEStronglyMeasurable[K] a μ) (hap : G.OutputApprox a)
    (hu : MeasurePreserving u ρ μ) (hv : MeasurePreserving v ρ μ)
    (h₁ : Y ≤ agreement ρ u v)
    (h₂ : (factor hR q hm).comap x ≤ agreement ρ u v) :
    pull hu a = pull hv a :=
  agreement_pull hu hv (sup_le h₁ h₂) (G.measurable_remaining hf ha hap)

end Graph

open ProbabilityTheory MeasurableSpace Szemeredi.Seeds

set_option maxHeartbeats 600000 in
/-- In the seed model, local marginals suffice for transferring a closed
identity of the local variables. The target graph need not be absolutely
continuous with respect to the reference. -/
theorem redraw_transfer {J I : Type*} [Fintype J] [Fintype I]
    {ω : Measure Λ} [IsProbabilityMeasure ρ] [IsProbabilityMeasure ω]
    {M : J → MeasurableSpace Λ} (hM : ∀ j, M j ≤ mΛ)
    (cg : ∀ j, @CountablyGenerated Λ (M j)) (hind : iIndep M ρ)
    (N : I → Set J) (hlaw : ∀ i D, MeasurableSet[localField M (N i)] D → ω D = ρ D)
    {Z : I → Type*} [∀ i, TopologicalSpace (Z i)] [∀ i, SecondCountableTopology (Z i)]
    [∀ i, MeasurableSpace (Z i)] [∀ i, BorelSpace (Z i)]
    (f : ∀ i, Λ → Z i) (hf : ∀ i, Measurable[localField M (N i)] (f i))
    {δ : (∀ i, Z i) → ℝ} (hδ : Continuous δ)
    {a b : H ρ} (hr : a = b)
    (hrep : ∀ᵐ z ∂ρ, a z - b z = δ (fun i => f i z))
    {w : Ω → Λ} (hw : MeasurePreserving w μ ω)
    {c d : H μ} (hout : ∀ᵐ z ∂μ, c z - d z = δ (fun i => f i (w z))) :
    c = d := by
  have hzero : ∀ᵐ z ∂ρ, (fun i => f i z) ∈ {v | δ v = 0} := by
    filter_upwards [hrep] with z hz
    rw [← hz, hr, sub_self]
  have ht := transfer_closed M cg hM hind N hlaw f hf
    (isClosed_eq hδ (continuous_const (y := 0))) hzero
  apply Lp.ext
  filter_upwards [hout, hw.quasiMeasurePreserving.ae ht] with z hz ht'
  exact sub_eq_zero.mp (hz.trans ht')

end Szemeredi.Moments
