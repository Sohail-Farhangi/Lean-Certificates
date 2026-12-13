module

public import Szemeredi.MomentsStep
public import Szemeredi.MomentsInitial

@[expose] public section
noncomputable section
open MeasureTheory Filter Szemeredi.Backward Set TopologicalSpace
open scoped Topology RealInnerProductSpace
namespace Szemeredi.Moments.Grid
open Szemeredi.Graph (Cell FaceAction box)


open ProbabilityTheory MeasurableSpace Szemeredi.Seeds

/-! ## Transfer of the redraw equality

Here Λ is a common seed model of the remaining hierarchy after the selected
node is duplicated. A and B are the observations on the original and duplicate
respectively. Their difference is evaluated by the same continuous function
of the paired local sections in the two couplings. -/

variable {Λ Ω Ω' : Type*} [ml : MeasurableSpace Λ] [mo : MeasurableSpace Ω]
  [mo' : MeasurableSpace Ω'] {ρ ω : Measure Λ} {μ : Measure Ω} {π : Measure Ω'}
  [IsProbabilityMeasure ρ] [IsProbabilityMeasure ω]
  {I N : Type*} [Fintype I] [Fintype N] {Z : I → Type*}
  [∀ i, TopologicalSpace (Z i)] [∀ i, SecondCountableTopology (Z i)]
  [∀ i, MeasurableSpace (Z i)] [∀ i, BorelSpace (Z i)]

/-- The two descriptions of the same scalar discrepancy use different
couplings. Each observation has its proper restricted marginal. -/
structure LocalPair (ρ ω : Measure Λ) (Z : I → Type*) [∀ i, TopologicalSpace (Z i)]
    [∀ i, MeasurableSpace (Z i)] (N : Type*) (A B : Λ → ℝ) (C D : Ω → ℝ)
    (μ : Measure Ω) where
  fields : N → MeasurableSpace Λ
  sub : ∀ n, fields n ≤ ml
  cg : ∀ n, @CountablyGenerated Λ (fields n)
  indep : iIndep fields ρ
  nodes : I → Set N
  cells : ∀ i E, MeasurableSet[localField fields (nodes i)] E → ω E = ρ E
  sections : ∀ i, Λ → Z i
  meas : ∀ i, Measurable[localField fields (nodes i)] (sections i)
  diff : (∀ i, Z i) → ℝ
  continuous : Continuous diff
  old : ∀ᵐ z ∂ρ, A z - B z = diff (fun i => sections i z)
  read : Ω → Λ
  mp : MeasurePreserving read μ ω
  new : ∀ᵐ z ∂μ, C z - D z = diff (fun i => sections i (read z))

theorem LocalPair.transport {A B : Λ → ℝ} {C D : Ω → ℝ} (P : LocalPair ρ ω Z N A B C D μ)
    (h : A =ᵐ[ρ] B) : C =ᵐ[μ] D := by
  have hzero : ∀ᵐ z ∂ρ, (fun i => P.sections i z) ∈ {y | P.diff y = 0} := by
    filter_upwards [P.old, h] with z hz he
    rw [← hz, he, sub_self]
  have ht := transfer_closed P.fields P.cg P.sub P.indep P.nodes P.cells P.sections P.meas
    (isClosed_eq P.continuous (continuous_const (y := 0))) hzero
  filter_upwards [P.new, P.mp.quasiMeasurePreserving.ae ht] with z hz he
  exact sub_eq_zero.mp (hz.trans he)

variable {J X S : Type*} {m : MeasurableSpace X} [mx : MeasurableSpace X]
  [Fintype J] [Semigroup S] [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
  [SecondCountableTopology X] [BorelSpace X]
  {E : FaceAction S J X} {ν : ProbabilityMeasure (Cell J X)}
  {q : Ultrafilter S} {z : Ω' → Pair J X} {j : J} {W : Type*} [MeasurableSpace W]
  (hd : E.consistent ν)
  (hz : MeasurePreserving z π (Szemeredi.Graph.limit q (E.motion.graph ν) : Measure (Pair J X)))
  [IsProbabilityMeasure π] (hm : m ≤ mx) {F : W × X → ℝ} {u v : Ω' → W}
  {ι ι' : Λ → Ω'} {C D : Ω → ℝ}

include hd hz in
theorem transfer_from_reference
    (hrel : Seeds.RelativeTo π (mx.comap (oldAt z j)) (oldOthers z j)
      (m.comap (oldAt z j)))
    (hu : Measurable[oldOthers z j] u)
    (hv : Measurable[MeasurableSpace.comap (Prod.snd ∘ z) inferInstance] v)
    (hF : Measurable F) {B : ℝ} (hB : ∀ t, ‖F t‖ ≤ B)
    (hstat : ∀ᵐ t ∂π, F (u t, oldAt z j t) = F (v t, newAt z j t))
    (hi : MeasurePreserving ι ρ π) (hi' : MeasurePreserving ι' ρ π)
    (hY : oldOthers z j ≤ agreement ρ ι ι')
    (hC : (factor (fun s => E.mp s j) q hm).comap (oldAt z j) ≤ agreement ρ ι ι')
    (P : LocalPair ρ ω Z N
      (fun t => F (u (ι t), oldAt z j (ι t))) (fun t => F (u (ι' t), oldAt z j (ι' t))) C D μ) :
    C =ᵐ[μ] D := by
  have h := reference_meas hd hz hm hrel hu hv hF hB hstat
  have ha := (h.mono (sup_le hY hC)).stronglyMeasurable_mk
  have hae := (h.mono (sup_le hY hC)).ae_eq_mk
  apply P.transport
  refine (hi.quasiMeasurePreserving.ae_eq_comp hae).trans
    (EventuallyEq.trans ?_ (hi'.quasiMeasurePreserving.ae_eq_comp hae).symm)
  have hcut (r : ℚ) : ∀ᵐ y ∂ρ,
      (h.mono (sup_le hY hC)).mk _ (ι y) < (r : ℝ) ↔
      (h.mono (sup_le hY hC)).mk _ (ι' y) < (r : ℝ) :=
    ha.measurable measurableSet_Iio
  filter_upwards [ae_all_iff.mpr hcut] with t ht
  by_contra he
  rcases lt_or_gt_of_ne he with hl | hr
  · obtain ⟨r, h₁, h₂⟩ := exists_rat_btwn hl
    exact h₂.not_gt ((ht r).mp h₁)
  · obtain ⟨r, h₁, h₂⟩ := exists_rat_btwn hr
    exact h₂.not_gt ((ht r).mpr h₁)

end Szemeredi.Moments.Grid
