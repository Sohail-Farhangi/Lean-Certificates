module

public import Mathlib.Dynamics.Ergodic.Extreme
public import Mathlib.Dynamics.Ergodic.RadonNikodym
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.Trim
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Kernel.CompProdEqIff
public import Mathlib.Probability.Kernel.Disintegration.Unique
public import Mathlib.Probability.StrongLaw
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mixing.FMZRepresentations
public import Mixing.FMZSystems

@[expose] public section

/-! ## Mixing.ErgodicBarycenters -/

section

namespace Mixing

open Filter MeasureTheory MeasureTheory.Measure ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

variable {G X Y : Type*} [Group G] [MeasurableSpace X] [MeasurableSpace Y]

/-- Ergodicity with respect to the entire acting group. -/
def System.IsErgodic (S : System G X) : Prop :=
  ∀ A : Set X, MeasurableSet A →
    (∀ g, S.act g ⁻¹' A =ᵐ[S.measure] A) → EventuallyEmptyOrUniv A (ae S.measure)

theorem System.ae_eq_const_of_invariance {S : System G X} (hS : S.IsErgodic)
    {W : Type*} [Nonempty W] [MeasurableSpace W]
    [HasCountableSeparatingOn W (MeasurableSet : Set W → Prop) univ]
    {f : X → W} (hf : Measurable f)
    (hInv : ∀ g, f ∘ S.act g =ᵐ[S.measure] f) :
    ∃ c, f =ᵐ[S.measure] Function.const X c := by
  apply exists_eventuallyEq_const_of_forall_separating MeasurableSet
  intro B hB
  change (∀ᵐ x ∂S.measure, x ∈ f ⁻¹' B) ∨ ∀ᵐ x ∂S.measure, x ∉ f ⁻¹' B
  apply eventuallyEmptyOrUniv_iff.mp
  apply hS _ (hf hB)
  intro g
  filter_upwards [hInv g] with x hx
  change (f (S.act g x) ∈ B) = (f x ∈ B)
  rw [show f (S.act g x) = f x from hx]

/-- Any finite invariant measure absolutely continuous with respect to an
ergodic probability measure is proportional to it. -/
theorem System.eq_smul_of_invariant_absolutelyContinuous {S : System G X} (hS : S.IsErgodic)
    (μ : Measure X) [IsFiniteMeasure μ]
    (hinv : ∀ g, MeasurePreserving (S.act g) μ μ) (hμ : μ ≪ S.measure) :
    μ = μ univ • S.measure := by
  obtain ⟨c, hc⟩ := S.ae_eq_const_of_invariance hS (measurable_rnDeriv μ S.measure)
    (fun g ↦ (hinv g).rnDeriv_comp_aeEq (S.preserves g))
  have hc' : μ = c • S.measure := by
    ext A hA
    rw [← Measure.setLIntegral_rnDeriv hμ, lintegral_congr_ae (hc.filter_mono
      (ae_mono Measure.restrict_le_self))]
    change (∫⁻ _ in A, c ∂S.measure) = _
    rw [setLIntegral_const, Measure.smul_apply, smul_eq_mul]
  have he := congrArg (fun m : Measure X ↦ m univ) hc'
  simp only [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one] at he
  rw [he]
  exact hc'

/-- An ergodic probability measure can be a barycenter of invariant probability
measures only when the measures in the kernel are almost everywhere equal to it.
This is the first-marginal argument in Lemma 1(i). -/
theorem ae_kernel_eq_of_ergodic_barycenter [StandardBorelSpace X] [Nonempty X]
    {S : System G X} (hS : S.IsErgodic)
    (ν : Measure Y) [IsProbabilityMeasure ν] (κ : Kernel Y X) [IsMarkovKernel κ]
    (havg : κ ∘ₘ ν = S.measure)
    (hinv : ∀ g, ∀ᵐ y ∂ν, MeasurePreserving (S.act g) (κ y) (κ y)) :
    ∀ᵐ y ∂ν, κ y = S.measure := by
  have hrestrict (E : Set Y) : κ ∘ₘ (ν.restrict E) = ν E • S.measure := by
    let τ := κ ∘ₘ (ν.restrict E)
    have hτ : τ ≤ S.measure := by
      apply Measure.le_iff.mpr
      intro A hA
      rw [← havg]
      change (ν.restrict E).bind κ A ≤ ν.bind κ A
      rw [Measure.bind_apply hA κ.aemeasurable, Measure.bind_apply hA κ.aemeasurable]
      exact lintegral_mono' Measure.restrict_le_self le_rfl
    have hτpres (g : G) : MeasurePreserving (S.act g) τ τ := by
      refine ⟨(S.preserves g).measurable, ?_⟩
      rw [Measure.map_comp _ κ (S.preserves g).measurable]
      apply Measure.comp_congr
      filter_upwards [ae_mono Measure.restrict_le_self (hinv g)] with y hy
      rw [Kernel.map_apply _ (S.preserves g).measurable, hy.map_eq]
    have huniv : τ univ = ν E := by
      change (ν.restrict E).bind κ univ = _
      rw [Measure.bind_apply MeasurableSet.univ κ.aemeasurable]
      simp
    exact (S.eq_smul_of_invariant_absolutelyContinuous hS τ hτpres hτ.absolutelyContinuous).trans
      (congrArg (fun a : ℝ≥0∞ ↦ a • S.measure) huniv)
  have hprod : ν ⊗ₘ κ = ν.prod S.measure := by
    apply Measure.ext_prod
    intro E A hE hA
    rw [Measure.compProd_apply_prod hE hA, Measure.prod_prod]
    change (∫⁻ y in E, κ y A ∂ν) = _
    rw [← Measure.bind_apply hA κ.aemeasurable]
    change (κ ∘ₘ (ν.restrict E)) A = _
    rw [hrestrict, Measure.smul_apply, smul_eq_mul]
  let ρ := ν ⊗ₘ κ
  have hfst : ρ.fst = ν := Measure.fst_compProd _ _
  have hκ : ρ = ρ.fst ⊗ₘ κ := by rw [hfst]
  have hconst : ρ = ρ.fst ⊗ₘ Kernel.const Y S.measure := by
    rw [hfst, Measure.compProd_const]
    exact hprod
  have h₁ := eq_condKernel_of_measure_eq_compProd κ hκ
  have h₂ := eq_condKernel_of_measure_eq_compProd (Kernel.const Y S.measure) hconst
  rw [hfst] at h₁ h₂
  filter_upwards [h₁, h₂] with y hy₁ hy₂
  exact hy₁.trans hy₂.symm

end Mixing
end

/-! ## Mixing.JoiningDisintegration -/

section

noncomputable section

namespace Mixing

open Filter MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory

variable {X Y Z G : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

private theorem map_compProd_second {ν : Measure Z} [IsFiniteMeasure ν]
    (κ : Kernel Z X) [IsMarkovKernel κ] {f : X → Y} (hf : Measurable f) :
    (ν ⊗ₘ κ).map (Prod.map id f) = ν ⊗ₘ κ.map f := by
  apply Measure.ext_prod
  intro A B hA hB
  have hmap : Measurable (Prod.map (id : Z → Z) f) := measurable_id.prodMap hf
  rw [Measure.map_apply hmap (hA.prod hB)]
  change (ν ⊗ₘ κ) (A ×ˢ (f ⁻¹' B)) = _
  rw [Measure.compProd_apply_prod hA (hf hB), Measure.compProd_apply_prod hA hB]
  simp_rw [Kernel.map_apply' _ hf _ hB]

/-- The joint law of a measurable coordinate and the original point. -/
def coordinateGraph (μ : Measure X) (π : X → Z) : Measure (Z × X) :=
  μ.map fun x ↦ (π x, x)

instance (μ : Measure X) [IsFiniteMeasure μ] (π : X → Z) :
    IsFiniteMeasure (coordinateGraph μ π) := Measure.isFiniteMeasure_map μ _

theorem coordinateGraph_fst (μ : Measure X) {π : X → Z} (hπ : Measurable π) :
    (coordinateGraph μ π).fst = μ.map π :=
  Measure.fst_map_prodMk hπ measurable_id

theorem coordinateGraph_snd (μ : Measure X) {π : X → Z} (hπ : Measurable π) :
    (coordinateGraph μ π).snd = μ := by
  change (μ.map fun x ↦ (π x, id x)).snd = μ
  rw [Measure.snd_map_prodMk hπ measurable_id, Measure.map_id]

theorem coordinateGraph_map {μ : Measure X} {f : X → Y} {π : Y → Z} (hf : Measurable f)
    (hπ : Measurable π) :
    (coordinateGraph μ (π ∘ f)).map (Prod.map id f) = coordinateGraph (μ.map f) π := by
  have h₁ : Measurable (fun x : X ↦ ((π ∘ f) x, x)) := (hπ.comp hf).prodMk measurable_id
  have h₂ : Measurable (fun y : Y ↦ (π y, y)) := hπ.prodMk measurable_id
  simp only [coordinateGraph]
  rw [Measure.map_map (measurable_id.prodMap hf) h₁, Measure.map_map h₂ hf]
  rfl

/-- Conditional measures for an invariant observable are themselves invariant. -/
theorem ae_preserves_condKernel_coordinateGraph [StandardBorelSpace X] [Nonempty X]
    {μ : Measure X} [IsProbabilityMeasure μ] {π : X → Z} (hπ : Measurable π)
    {f : X → X} (hf : MeasurePreserving f μ μ) (hfix : π ∘ f = π) :
    ∀ᵐ z ∂μ.map π, MeasurePreserving f ((coordinateGraph μ π).condKernel z)
      ((coordinateGraph μ π).condKernel z) := by
  let ρ := coordinateGraph μ π
  have hprob : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff (hπ.prodMk measurable_id).aemeasurable).2 inferInstance
  let κ := ρ.condKernel
  have hfst := coordinateGraph_fst μ hπ
  have hρ : ρ = ρ.fst ⊗ₘ κ := (ρ.disintegrate κ).symm
  have hmap : ρ = ρ.fst ⊗ₘ κ.map f := by
    rw [← map_compProd_second κ hf.measurable, ← hρ]
    have he := coordinateGraph_map hf.measurable hπ (μ := μ)
    rw [hfix, hf.map_eq] at he
    exact he.symm
  have hae := eq_condKernel_of_measure_eq_compProd (κ.map f) hmap
  rw [← hfst]
  filter_upwards [hae] with z hz
  exact ⟨hf.measurable, (Kernel.map_apply κ hf.measurable z).symm.trans hz⟩

/-- The disintegration of a joining over an invariant factor of its second
coordinate has the correct marginals and diagonal invariance. This is Lemma 1(i). -/
theorem lemma1_i [Group G] [Countable G] [StandardBorelSpace X] [StandardBorelSpace Y]
    [Nonempty X] [Nonempty Y] {S : System G X} {T : System G Y}
    (hS : S.IsErgodic) {joining : Measure (X × Y)} [IsProbabilityMeasure joining]
    (hj : IsJoining S T joining)
    {π : Y → Z} (hπ : Measurable π) (hfix : ∀ g, π ∘ T.act g = π) :
    ∀ᵐ z ∂T.measure.map π,
      MeasurePreserving Prod.fst
        ((coordinateGraph joining (π ∘ Prod.snd)).condKernel z) S.measure ∧
      MeasurePreserving Prod.snd
        ((coordinateGraph joining (π ∘ Prod.snd)).condKernel z)
        ((coordinateGraph T.measure π).condKernel z) ∧
      ∀ g, MeasurePreserving (S.prodAct T g)
        ((coordinateGraph joining (π ∘ Prod.snd)).condKernel z)
        ((coordinateGraph joining (π ∘ Prod.snd)).condKernel z) := by
  let ν := T.measure.map π
  have hν : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hπ.aemeasurable).2
    inferInstance
  let q := π ∘ (Prod.snd : X × Y → Y)
  have hq : Measurable q := hπ.comp measurable_snd
  have hbase : joining.map q = ν := by rw [← Measure.map_map hπ measurable_snd, hj.snd.map_eq]
  let ρ := coordinateGraph joining q
  let κ := ρ.condKernel
  have hfst : ρ.fst = ν := (coordinateGraph_fst joining hq).trans hbase
  have hρ : ρ = ν ⊗ₘ κ := by
    rw [← hfst]
    exact (ρ.disintegrate κ).symm
  have hinv (g : G) : ∀ᵐ z ∂ν, MeasurePreserving (S.prodAct T g) (κ z) (κ z) := by
    rw [← hbase]
    refine ae_preserves_condKernel_coordinateGraph hq (hj.invariant g) ?_
    funext w
    exact congrFun (hfix g) w.2
  have hleftavg : (κ.map Prod.fst) ∘ₘ ν = S.measure := by
    rw [← Measure.map_comp ν κ measurable_fst, ← Measure.snd_compProd, ← hρ,
      coordinateGraph_snd joining hq, hj.fst.map_eq]
  have hleftinv (g : G) : ∀ᵐ z ∂ν,
      MeasurePreserving (S.act g) ((κ.map Prod.fst) z) ((κ.map Prod.fst) z) := by
    filter_upwards [hinv g] with z hz
    rw [Kernel.map_apply κ measurable_fst]
    refine ⟨(S.preserves g).measurable, ?_⟩
    have hcomm : S.act g ∘ Prod.fst = Prod.fst ∘ S.prodAct T g := rfl
    rw [Measure.map_map (S.preserves g).measurable measurable_fst, hcomm,
      ← Measure.map_map measurable_fst hz.measurable, hz.map_eq]
  have hMarkov : IsMarkovKernel (κ.map Prod.fst) := Kernel.IsMarkovKernel.map κ measurable_fst
  have hleft := ae_kernel_eq_of_ergodic_barycenter hS ν (κ.map Prod.fst) hleftavg hleftinv
  let σ := coordinateGraph T.measure π
  have hσfst : σ.fst = ν := coordinateGraph_fst T.measure hπ
  have hrightEq : σ = σ.fst ⊗ₘ κ.map Prod.snd := by
    rw [hσfst, ← map_compProd_second κ measurable_snd, ← hρ,
      coordinateGraph_map measurable_snd hπ, hj.snd.map_eq]
  have hright := eq_condKernel_of_measure_eq_compProd (κ.map Prod.snd) hrightEq
  rw [hσfst] at hright
  filter_upwards [hleft, hright, ae_all_iff.2 hinv] with z hz₁ hz₂ hz₃
  exact ⟨⟨measurable_fst, (Kernel.map_apply κ measurable_fst z).symm.trans hz₁⟩,
    ⟨measurable_snd, (Kernel.map_apply κ measurable_snd z).symm.trans hz₂⟩, hz₃⟩

/-- The system with the same action and a new invariant probability measure. -/
def System.withInvariantMeasure [Group G] (T : System G Y) (μ : Measure Y)
    [IsProbabilityMeasure μ] (h : ∀ g, MeasurePreserving (T.act g) μ μ) : System G Y :=
  ⟨μ, inferInstance, T.act, T.act_one, T.act_mul, h⟩

/-- The componentwise-to-global direction of Lemma 1(iii). -/
theorem lemma1_iii_of_componentwise_disjoint
    [Group G] [Countable G] [StandardBorelSpace X] [StandardBorelSpace Y]
    [Nonempty X] [Nonempty Y] {S : System G X} {T : System G Y}
    (hS : S.IsErgodic) {π : Y → Z} (hπ : Measurable π) (hfix : ∀ g, π ∘ T.act g = π)
    (hdis : ∀ᵐ z ∂T.measure.map π,
      ∀ hInv : ∀ g, MeasurePreserving (T.act g) ((coordinateGraph T.measure π).condKernel z)
        ((coordinateGraph T.measure π).condKernel z),
      Disjoint S (T.withInvariantMeasure ((coordinateGraph T.measure π).condKernel z) hInv)) :
    Disjoint S T := by
  intro joining hj
  have hprob : IsProbabilityMeasure joining := hj.probability
  let ν := T.measure.map π
  have hν : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hπ.aemeasurable).2
    inferInstance
  let q := π ∘ (Prod.snd : X × Y → Y)
  have hq : Measurable q := hπ.comp measurable_snd
  let ρ := coordinateGraph joining q
  let σ := coordinateGraph T.measure π
  let κ := ρ.condKernel
  let η := σ.condKernel
  have hρfst : ρ.fst = ν := by
    rw [coordinateGraph_fst joining hq]
    change joining.map (π ∘ Prod.snd) = _
    rw [← Measure.map_map hπ measurable_snd, hj.snd.map_eq]
  have hσfst : σ.fst = ν := coordinateGraph_fst T.measure hπ
  have hκ : κ ∘ₘ ν = joining := by
    rw [← hρfst, ← Measure.snd_compProd, ρ.disintegrate κ, coordinateGraph_snd joining hq]
  have hη : η ∘ₘ ν = T.measure := by
    rw [← hσfst, ← Measure.snd_compProd, σ.disintegrate η, coordinateGraph_snd T.measure hπ]
  have hInv : ∀ᵐ z ∂ν, ∀ g, MeasurePreserving (T.act g) (η z) (η z) := by
    apply ae_all_iff.2
    intro g
    exact ae_preserves_condKernel_coordinateGraph hπ (T.preserves g) (hfix g)
  have hJoin := lemma1_i hS hj hπ hfix
  have heq : ∀ᵐ z ∂ν, κ z = S.measure.prod (η z) := by
    filter_upwards [hInv, hJoin, hdis] with z hIz hz hd
    exact hd hIz (κ z) ⟨inferInstance, hz.1, hz.2.1, hz.2.2⟩
  apply Measure.ext_prod
  intro A B hA hB
  rw [Measure.prod_prod, ← hκ, ← hη]
  change ν.bind κ (A ×ˢ B) = S.measure A * ν.bind η B
  rw [Measure.bind_apply (hA.prod hB) κ.aemeasurable, Measure.bind_apply hB η.aemeasurable,
    ← lintegral_const_mul _ (η.measurable_coe hB)]
  apply lintegral_congr_ae
  filter_upwards [heq] with z hz
  rw [hz, Measure.prod_prod]

end Mixing
end
end

/-! ## Mixing.GeneratedSigma -/

section

noncomputable section

namespace Mixing

open MeasureTheory Set Filter

variable {G X : Type*} [CommGroup G] [m : MeasurableSpace X]

/-- The sub-σ-algebra generated modulo null sets by the images of the ultrafilter operators. -/
@[instance_reducible]
def System.generatedSigma (S : System G X) (P : Set (Ultrafilter G)) : MeasurableSpace X :=
  MeasurableSpace.generateFrom
    {A | MeasurableSet A ∧ S.measure A = 0 ∨
      ∃ p ∈ P, ∃ f : Lp ℂ 2 S.measure, ∃ B : Set ℂ,
        MeasurableSet B ∧ A = (ultrafilterOperator S.koopmanRep p f) ⁻¹' B}

theorem System.generatedSigma_le (S : System G X) (P : Set (Ultrafilter G)) :
    S.generatedSigma P ≤ m := by
  apply MeasurableSpace.generateFrom_le
  rintro A (⟨hA, _⟩ | ⟨p, _, f, B, hB, rfl⟩)
  · exact hA
  · exact (Lp.stronglyMeasurable _).measurable hB

theorem System.generatedSigma_measurableSet_null (S : System G X) (P : Set (Ultrafilter G))
    {A : Set X} (hA : MeasurableSet A) (hnull : S.measure A = 0) :
    @MeasurableSet X (S.generatedSigma P) A :=
  MeasurableSpace.measurableSet_generateFrom (Or.inl ⟨hA, hnull⟩)

theorem System.generatedSigma_measurable_image (S : System G X) (P : Set (Ultrafilter G))
    {p : Ultrafilter G} (hp : p ∈ P) (f : Lp ℂ 2 S.measure) :
    @Measurable X ℂ (S.generatedSigma P) _ (ultrafilterOperator S.koopmanRep p f) :=
  fun B hB ↦ MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨p, hp, f, B, hB, rfl⟩)

theorem System.generatedSigma_measurable_of_ae_eq (S : System G X) (P : Set (Ultrafilter G))
    {f h : X → ℂ} (hf : Measurable f) (hh : @Measurable X ℂ (S.generatedSigma P) _ h)
    (heq : f =ᵐ[S.measure] h) : @Measurable X ℂ (S.generatedSigma P) _ f := by
  intro B hB
  let A := f ⁻¹' B
  let C := h ⁻¹' B
  have hC : @MeasurableSet X (S.generatedSigma P) C := hh hB
  have hAm : MeasurableSet A := hf hB
  have hCm : MeasurableSet C := S.generatedSigma_le P C hC
  have hAC : S.measure (A \ C) = 0 := by
    apply measure_mono_null _ (ae_iff.mp heq)
    intro x hx he
    apply hx.2
    change h x ∈ B
    rw [← he]
    exact hx.1
  have hCA : S.measure (C \ A) = 0 := by
    apply measure_mono_null _ (ae_iff.mp heq)
    intro x hx he
    apply hx.2
    change f x ∈ B
    rw [he]
    exact hx.1
  have he : A = (A \ C) ∪ (C \ (C \ A)) := by
    ext x
    simp only [Set.mem_union, Set.mem_sdiff]
    tauto
  show @MeasurableSet X (S.generatedSigma P) A
  rw [he]
  exact (S.generatedSigma_measurableSet_null P (hAm.diff hCm) hAC).union
    (hC.diff (S.generatedSigma_measurableSet_null P (hCm.diff hAm) hCA))

/-- Ultrafiltration commutes with the original action, so the generated σ-algebra is invariant. -/
theorem System.generatedSigma_act_measurable (S : System G X) (P : Set (Ultrafilter G)) (g : G) :
    @Measurable X X (S.generatedSigma P) (S.generatedSigma P) (S.act g) := by
  apply @measurable_generateFrom _ _ (S.generatedSigma P)
  rintro A (⟨hA, hzero⟩ | ⟨p, hp, f, B, hB, rfl⟩)
  · apply S.generatedSigma_measurableSet_null P ((S.preserves g).measurable hA)
    rw [(S.preserves g).measure_preimage hA.nullMeasurableSet, hzero]
  · have hmeas := S.generatedSigma_measurable_image P hp (S.koopmanRep g f)
    have hc := Lp.coeFn_compMeasurePreserving (ultrafilterOperator S.koopmanRep p f) (S.preserves g)
    change S.koopmanRep g (ultrafilterOperator S.koopmanRep p f) =ᵐ[S.measure]
      (ultrafilterOperator S.koopmanRep p f) ∘ S.act g at hc
    rw [ultrafilterOperator_commute S.koopmanRep p g f] at hc
    exact (S.generatedSigma_measurable_of_ae_eq P
      ((Lp.stronglyMeasurable _).measurable.comp (S.preserves g).measurable) hmeas hc.symm) hB

/-- A copy of a type carrying the indicated measurable space. -/
def WithSigma {X : Type*} (_ : MeasurableSpace X) : Type _ := X

instance {X : Type*} (m' : MeasurableSpace X) : MeasurableSpace (WithSigma m') := m'

/-- The factor endowed with the generated σ-algebra and the restricted measure. -/
def System.generatedFactor (S : System G X) (P : Set (Ultrafilter G)) :
    System G (WithSigma (S.generatedSigma P)) := by
  change @System G X _ (S.generatedSigma P)
  let μ' : @Measure X (S.generatedSigma P) := S.measure.trim (S.generatedSigma_le P)
  refine @System.mk G X _ (S.generatedSigma P) μ' ⟨?_⟩ S.act S.act_one S.act_mul ?_
  · rw [trim_measurableSet_eq _ (@MeasurableSet.univ X (S.generatedSigma P)), measure_univ]
  · intro g
    let h := S.generatedSigma_le P
    have hmeas := S.generatedSigma_act_measurable P g
    refine @MeasurePreserving.mk X X (S.generatedSigma P) (S.generatedSigma P)
      (S.act g) μ' μ' hmeas ?_
    refine @Measure.ext X (S.generatedSigma P) _ _ ?_
    intro A hA
    rw [@Measure.map_apply X X (S.generatedSigma P) (S.generatedSigma P) μ' (S.act g) hmeas A hA,
      trim_measurableSet_eq h (hmeas hA),
      trim_measurableSet_eq h hA, (S.preserves g).measure_preimage (h A hA).nullMeasurableSet]

/-- The identity on points is the factor map to the generated sub-σ-algebra. -/
def System.generatedFactorMap (S : System G X) (P : Set (Ultrafilter G)) :
    FactorMap S (S.generatedFactor P) := by
  refine ⟨id, ⟨?_, ?_⟩, fun _ ↦ rfl⟩
  · exact measurable_id'' (S.generatedSigma_le P)
  · exact (trim_eq_map (S.generatedSigma_le P)).symm

theorem System.mem_range_generatedFactor_pullback {S : System G X} {P : Set (Ultrafilter G)}
    {f : Lp ℂ 2 S.measure} (hf : @Measurable X ℂ (S.generatedSigma P) _ f) :
    f ∈ Set.range (S.generatedFactorMap P).pullback := by
  have hm := S.generatedSigma_le P
  let f' : WithSigma (S.generatedSigma P) → ℂ := f
  have hmf : MemLp f' 2 (S.generatedFactor P).measure := by
    change @eLpNorm X ℂ _ _ (S.generatedSigma P) f 2 (S.measure.trim hm) < ⊤
    rw [eLpNorm_trim hm hf.stronglyMeasurable]
    exact (Lp.memLp f).eLpNorm_lt_top
  refine ⟨hmf.toLp f', Lp.ext ?_⟩
  have he := Lp.coeFn_compMeasurePreserving (hmf.toLp f') (S.generatedFactorMap P).preserves
  have he' := (S.generatedFactorMap P).preserves.quasiMeasurePreserving.ae_eq_comp hmf.coeFn_toLp
  exact he.trans he'

/-- In Lemma 8, the image of each Koopman ultrafilter operator pulls back from
the factor generated by the family of its images. -/
theorem System.range_ultrafilterOperator_le_generatedFactor_pullback
    (S : System G X) (P : Set (Ultrafilter G)) {p : Ultrafilter G} (hp : p ∈ P) :
    Set.range (ultrafilterOperator S.koopmanRep p) ⊆ Set.range (S.generatedFactorMap P).pullback := by
  rintro _ ⟨f, rfl⟩
  exact S.mem_range_generatedFactor_pullback (S.generatedSigma_measurable_image P hp f)

/-- A bounded normal operator and its square have the same closed range. -/
theorem closure_range_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : H →L[ℂ] H) (hA : IsStarNormal A) :
    closure (Set.range (⇑(A ^ 2 : H →L[ℂ] H))) = closure (Set.range A) := by
  let _ : IsStarNormal A := hA
  have h : (A ^ 2 : H →L[ℂ] H).range.topologicalClosure = A.range.topologicalClosure := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, ← Submodule.orthogonal_orthogonal_eq_closure,
      normal_range_orthogonal (A ^ 2) (inferInstance : IsStarNormal (A ^ 2)),
      normal_range_orthogonal A hA, normal_ker_pow A hA (by decide)]
  exact congrArg (fun W : Submodule ℂ H ↦ (W : Set H)) h

/-- The iterated generated factor still contains the images of all the ultrafilter
operators on the original space, as pulled-back L² vectors. -/
theorem System.range_ultrafilterOperator_le_iteratedFactor_pullback
    (S : System G X) (P : Set (Ultrafilter G)) {p : Ultrafilter G} (hp : p ∈ P) :
    Set.range (ultrafilterOperator S.koopmanRep p) ⊆
      Set.range ((S.generatedFactorMap P).pullback.comp
        ((S.generatedFactor P).generatedFactorMap P).pullback) := by
  let A := ultrafilterOperator S.koopmanRep p
  let F := S.generatedFactorMap P
  let F' := (S.generatedFactor P).generatedFactorMap P
  let J := F.pullback.comp F'.pullback
  have hA := ultrafilterOperator_normal S.koopmanRep p
  have hsq : Set.range (⇑(A ^ 2 : Lp ℂ 2 S.measure →L[ℂ] Lp ℂ 2 S.measure)) ⊆ Set.range J := by
    rintro _ ⟨f, rfl⟩
    obtain ⟨f', hf'⟩ := S.range_ultrafilterOperator_le_generatedFactor_pullback P hp ⟨f, rfl⟩
    obtain ⟨f'', hf''⟩ := (S.generatedFactor P).range_ultrafilterOperator_le_generatedFactor_pullback
      P hp ⟨f', rfl⟩
    refine ⟨f'', ?_⟩
    change F.pullback (F'.pullback f'') = (A ^ 2) f
    calc
      _ = F.pullback (ultrafilterOperator (S.generatedFactor P).koopmanRep p f') := congrArg _ hf''
      _ = A (F.pullback f') := F.intertwines_pullback.ultrafilter p f'
      _ = (A ^ 2) f := by rw [hf', pow_two]; rfl
  have heq := closure_range_sq A hA
  have hcl := closure_minimal hsq J.isometry.isClosedEmbedding.isClosed_range
  rw [heq] at hcl
  exact subset_closure.trans hcl

/-- Lemma 8 in its σ-algebra formulation. Forming the generated factor twice gives
the same σ-algebra on the underlying points. -/
theorem System.generatedSigma_idempotent (S : System G X) (P : Set (Ultrafilter G)) :
    (S.generatedFactor P).generatedSigma P = S.generatedSigma P := by
  let T := S.generatedFactor P
  let F := S.generatedFactorMap P
  let F' := T.generatedFactorMap P
  apply le_antisymm (T.generatedSigma_le P)
  apply MeasurableSpace.generateFrom_le
  rintro A (⟨hA, hzero⟩ | ⟨p, hp, f, B, hB, rfl⟩)
  · have hMeas := S.generatedSigma_measurableSet_null P hA hzero
    apply T.generatedSigma_measurableSet_null P hMeas
    exact (trim_measurableSet_eq (S.generatedSigma_le P) hMeas).trans hzero
  · let v := ultrafilterOperator S.koopmanRep p f
    have hv := S.generatedSigma_measurable_image P hp f
    obtain ⟨w, hw⟩ := S.range_ultrafilterOperator_le_iteratedFactor_pullback P hp ⟨f, rfl⟩
    have h1 := Lp.coeFn_compMeasurePreserving w F'.preserves
    have h2 := Lp.coeFn_compMeasurePreserving (F'.pullback w) F.preserves
    have hwv : (w : WithSigma (T.generatedSigma P) → ℂ) =ᵐ[S.measure] v :=
      ((h2.trans (F.preserves.quasiMeasurePreserving.ae_eq_comp h1)).symm).trans
        (Filter.EventuallyEq.of_eq (congrArg (fun u : Lp ℂ 2 S.measure ↦ (u : X → ℂ)) hw))
    have hwm := (Lp.stronglyMeasurable w).measurable
    have hwm' : @Measurable X ℂ (S.generatedSigma P) _ w :=
      fun B hB ↦ T.generatedSigma_le P (w ⁻¹' B) (hwm hB)
    have hwv' : (w : WithSigma (T.generatedSigma P) → ℂ) =ᵐ[T.measure] v :=
      ae_eq_trim_of_measurable (S.generatedSigma_le P) hwm' hv hwv
    exact T.generatedSigma_measurable_of_ae_eq P hv hwm hwv'.symm hB

/-- A factor map pulls sets in the generated σ-algebra back into the corresponding
generated σ-algebra of the extension. -/
theorem FactorMap.measurable_generatedSigma {Y : Type*} [MeasurableSpace Y]
    {S : System G X} {T : System G Y} (f : FactorMap S T) {P Q : Set (Ultrafilter G)}
    (hPQ : P ⊆ Q) :
    @Measurable X Y (S.generatedSigma Q) (T.generatedSigma P) f.toFun := by
  apply @measurable_generateFrom _ _ (S.generatedSigma Q)
  rintro A (⟨hA, hzero⟩ | ⟨p, hp, v, B, hB, rfl⟩)
  · apply S.generatedSigma_measurableSet_null Q (f.preserves.measurable hA)
    rw [f.preserves.measure_preimage hA.nullMeasurableSet, hzero]
  · have hMeas := S.generatedSigma_measurable_image Q (hPQ hp) (f.pullback v)
    have he := Lp.coeFn_compMeasurePreserving (ultrafilterOperator T.koopmanRep p v) f.preserves
    change f.pullback (ultrafilterOperator T.koopmanRep p v) =ᵐ[S.measure]
      (ultrafilterOperator T.koopmanRep p v) ∘ f.toFun at he
    have hcomm : f.pullback (ultrafilterOperator T.koopmanRep p v) =
        ultrafilterOperator S.koopmanRep p (f.pullback v) :=
      f.intertwines_pullback.ultrafilter p v
    rw [hcomm] at he
    exact (S.generatedSigma_measurable_of_ae_eq Q
      ((Lp.stronglyMeasurable _).measurable.comp f.preserves.measurable) hMeas he.symm) hB

end Mixing
end
end

/-! ## Mixing.CountableJoinings -/

section

namespace Mixing

open MeasureTheory Set

variable {G ι : Type*} [CommGroup G] {X : ι → Type*} [mX : ∀ i, MeasurableSpace (X i)]

/-- A joining of a family of systems is an invariant probability measure on the
product space with the given coordinate marginals. -/
structure IsFamilyJoining (S : ∀ i, System G (X i)) (μ : Measure (∀ i, X i)) : Prop where
  probability : IsProbabilityMeasure μ
  coordinate : ∀ i, MeasurePreserving (fun x : ∀ j, X j ↦ x i) μ (S i).measure
  invariant : ∀ g, MeasurePreserving (fun x i ↦ (S i).act g (x i)) μ μ

variable {S : ∀ i, System G (X i)} {μ : Measure (∀ i, X i)}

def IsFamilyJoining.system (h : IsFamilyJoining S μ) : System G (∀ i, X i) where
  measure := μ
  probability := h.probability
  act g x i := (S i).act g (x i)
  act_one := by
    funext x i
    exact congrFun (S i).act_one (x i)
  act_mul g k := by
    funext x i
    exact congrFun ((S i).act_mul g k) (x i)
  preserves := h.invariant

def IsFamilyJoining.coordinateFactor (h : IsFamilyJoining S μ) (i : ι) :
    FactorMap h.system (S i) :=
  ⟨fun x ↦ x i, h.coordinate i, fun _ ↦ rfl⟩

/-- Lemma 9 in its σ-algebra formulation. A joining of systems generated by
individual ultrafilter families is generated by their union. -/
theorem lemma9_generatedSigma (h : IsFamilyJoining S μ)
    (P : ι → Set (Ultrafilter G))
    (hgen : ∀ i, (S i).generatedSigma (P i) = mX i) :
    h.system.generatedSigma (⋃ i, P i) = (inferInstance : MeasurableSpace (∀ i, X i)) := by
  apply le_antisymm (h.system.generatedSigma_le _)
  have hc (i : ι) :
      @Measurable (∀ i, X i) (X i) (h.system.generatedSigma (⋃ i, P i)) _
        (fun x ↦ x i) := by
    have hi := (h.coordinateFactor i).measurable_generatedSigma (subset_iUnion P i)
    rw [hgen i] at hi
    exact hi
  have hid : @Measurable (∀ i, X i) (∀ i, X i) (h.system.generatedSigma (⋃ i, P i)) _ id :=
    @Measurable.of_eval _ _ _ (h.system.generatedSigma (⋃ i, P i)) _ _ hc
  simpa only [measurable_iff_comap_le, MeasurableSpace.comap_id] using hid

end Mixing
end

/-! ## Mixing.BoundedKoopman -/

/-! # Bounded observables and weak Koopman limits -/

section

open Filter MeasureTheory Set
open scoped BigOperators ComplexConjugate Topology

namespace Mixing

variable {G X A : Type*} [CommGroup G] [MeasurableSpace X] [MeasurableSpace A]

private def aeNormBounded (μ : Measure X) (C : ℝ) : Set (Lp ℂ 2 μ) :=
  {f | ∀ᵐ x ∂μ, ‖f x‖ ≤ C}

private theorem convex_aeNormBounded (μ : Measure X) (C : ℝ) :
    Convex ℝ (aeNormBounded μ C) := by
  intro f hf g hg a b ha hb hab
  change ∀ᵐ x ∂μ, ‖(a • f + b • g : Lp ℂ 2 μ) x‖ ≤ C
  filter_upwards [hf, hg, Lp.coeFn_add (a • f) (b • g),
    Lp.coeFn_smul a f, Lp.coeFn_smul b g] with x hfx hgx hAdd hAf hBg
  change ‖f x‖ ≤ C at hfx
  change ‖g x‖ ≤ C at hgx
  rw [hAdd, Pi.add_apply, hAf, hBg, Pi.smul_apply, Pi.smul_apply]
  calc
    _ ≤ ‖a • f x‖ + ‖b • g x‖ := norm_add_le _ _
    _ = a * ‖f x‖ + b * ‖g x‖ := by
      simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * C + b * C :=
      add_le_add (mul_le_mul_of_nonneg_left hfx ha) (mul_le_mul_of_nonneg_left hgx hb)
    _ = C := by rw [← add_mul, hab, one_mul]

private theorem isClosed_aeNormBounded (μ : Measure X) (C : ℝ) :
    IsClosed (aeNormBounded μ C) := by
  apply IsSeqClosed.isClosed
  intro f v hf hv
  obtain ⟨φ, _, hφ⟩ := (tendstoInMeasure_of_tendsto_Lp hv).exists_seq_tendsto_ae
  have hAll : ∀ᵐ x ∂μ, ∀ n, ‖f n x‖ ≤ C := ae_all_iff.mpr hf
  change ∀ᵐ x ∂μ, ‖v x‖ ≤ C
  filter_upwards [hφ, hAll] with x hLim hBound
  exact le_of_tendsto' hLim.norm fun n => hBound (φ n)

namespace BoundedObservable

/-- Clip a measurable L² representative to obtain a pointwise bounded version. -/
noncomputable def ofLp {μ : Measure X} {q : ENNReal} (f : Lp ℂ q μ) (C : ℝ) (hC : 0 ≤ C) :
    BoundedObservable X where
  toFun x := if ‖f x‖ ≤ C then f x else 0
  measurable := Measurable.ite
    (measurableSet_le (Lp.stronglyMeasurable f).measurable.norm measurable_const)
      (Lp.stronglyMeasurable f).measurable measurable_const
  bound := C
  bound_nonneg := hC
  norm_le x := by split_ifs with h <;> simpa

theorem ofLp_ae {μ : Measure X} {q : ENNReal} (f : Lp ℂ q μ) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) :
    BoundedObservable.ofLp f C hC =ᵐ[μ] f := by
  filter_upwards [h] with x hx
  exact ite_eq_left hx

theorem l2_ofLp {μ : Measure X} [IsFiniteMeasure μ] (f : Lp ℂ 2 μ) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) :
    (BoundedObservable.ofLp f C hC).l2 μ = f := by
  apply Lp.ext
  exact ((BoundedObservable.ofLp f C hC).coe_l2 μ).trans (ofLp_ae f C hC h)

/-- A pointwise bounded representative of an arbitrary L∞ class. -/
noncomputable def ofLInf {μ : Measure X} (f : Lp ℂ ⊤ μ) : BoundedObservable X :=
  ofLp f (lpNorm f ⊤ μ) lpNorm_nonneg

theorem ofLInf_ae {μ : Measure X} (f : Lp ℂ ⊤ μ) : ofLInf f =ᵐ[μ] f :=
  ofLp_ae f _ _ (ae_le_lpNorm_exponent_top (Lp.memLp f))

private noncomputable def ofSimpleFunc (f : SimpleFunc X ℂ) : BoundedObservable X where
  toFun := f
  measurable := f.measurable
  bound := ∑ c ∈ f.range, ‖c‖
  bound_nonneg := Finset.sum_nonneg (fun c _ => norm_nonneg c)
  norm_le x := Finset.single_le_sum (fun c _ => norm_nonneg c) (f.mem_range_self x)

/-- Bounded measurable observables are dense in L² on a finite measure space. -/
theorem denseRange_l2 (μ : Measure X) [IsFiniteMeasure μ] :
    DenseRange (fun f : BoundedObservable X => f.l2 μ) := by
  have h : Dense (range (fun f : Lp.simpleFunc ℂ 2 μ => (f : Lp ℂ 2 μ))) :=
    Lp.simpleFunc.denseRange (by norm_num)
  apply h.mono
  rintro _ ⟨f, rfl⟩
  refine ⟨ofSimpleFunc (Lp.simpleFunc.toSimpleFunc f), ?_⟩
  apply Lp.ext
  exact ((ofSimpleFunc (Lp.simpleFunc.toSimpleFunc f)).coe_l2 μ).trans
    (Lp.simpleFunc.toSimpleFunc_eq_toFun f)

end BoundedObservable

namespace System

/-- The translated observable represents the Koopman vector. -/
theorem koopman_ae_observable (T : System G X) (g : G) (f : BoundedObservable X) :
    T.koopmanRep g (f.l2 T.measure) =ᵐ[T.measure] T.translated g f := by
  exact (Lp.coeFn_compMeasurePreserving (f.l2 T.measure) (T.preserves g)).trans
    ((T.preserves g).quasiMeasurePreserving.ae_eq_comp (f.coe_l2 T.measure))

/-- Weak Koopman limits preserve the essential uniform bound. -/
theorem ultrafilterOperator_ae_bound (T : System G X) (p : Ultrafilter G)
    (f : BoundedObservable X) :
    ∀ᵐ x ∂T.measure, ‖ultrafilterOperator T.koopmanRep p (f.l2 T.measure) x‖ ≤ f.bound := by
  let C := aeNormBounded T.measure f.bound
  have hC : IsClosed ((toWeakSpace ℂ (Lp ℂ 2 T.measure)) '' C) := by
    have h := (convex_aeNormBounded T.measure f.bound).toWeakSpace_closure ℂ
    rw [(isClosed_aeNormBounded T.measure f.bound).closure_eq] at h
    rw [h]
    exact isClosed_closure
  have hlim := tendsto_weakSpace_of_tendsto_inner
    (fun z => tendsto_ultrafilterOperator_coeff T.koopmanRep p z (f.l2 T.measure))
  have hMem := hC.mem_of_tendsto hlim (Eventually.of_forall fun g => by
    refine ⟨_, ?_, rfl⟩
    change ∀ᵐ x ∂T.measure, ‖T.koopmanRep g (f.l2 T.measure) x‖ ≤ f.bound
    filter_upwards [T.koopman_ae_observable g f] with x hx
    rw [hx]
    exact f.norm_le _)
  obtain ⟨v, hv, heq⟩ := hMem
  exact (toWeakSpace ℂ (Lp ℂ 2 T.measure)).injective heq ▸ hv

/-- A bounded representative of the weak Koopman limit, written Tᵖf in the paper. -/
noncomputable def ultrafilterTranslate (T : System G X) (p : Ultrafilter G)
    (f : BoundedObservable X) : BoundedObservable X :=
  BoundedObservable.ofLp (ultrafilterOperator T.koopmanRep p (f.l2 T.measure))
    f.bound f.bound_nonneg

theorem ultrafilterTranslate_ae (T : System G X) (p : Ultrafilter G)
    (f : BoundedObservable X) :
    T.ultrafilterTranslate p f =ᵐ[T.measure] ultrafilterOperator T.koopmanRep p (f.l2 T.measure) :=
  BoundedObservable.ofLp_ae _ _ _ (T.ultrafilterOperator_ae_bound p f)

theorem l2_ultrafilterTranslate (T : System G X) (p : Ultrafilter G)
    (f : BoundedObservable X) :
    (T.ultrafilterTranslate p f).l2 T.measure = ultrafilterOperator T.koopmanRep p (f.l2 T.measure) :=
  BoundedObservable.l2_ofLp _ _ _ (T.ultrafilterOperator_ae_bound p f)

/-- Pairing with a pulled-back observable gives the associated weighted integral. -/
theorem inner_pullback_observable
    {μ : Measure A} {ν : Measure X} [IsFiniteMeasure μ]
    {π : A → X} (hπ : MeasurePreserving π μ ν)
    (B : BoundedObservable A) (f : BoundedObservable X)
    {v : Lp ℂ 2 ν} (hv : v =ᵐ[ν] f) :
    inner ℂ (B.conjugate.l2 μ) (Lp.compMeasurePreserving π hπ v) =
      ∫ a, B a * f (π a) ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [B.conjugate.coe_l2 μ, Lp.coeFn_compMeasurePreserving v hπ,
    hπ.quasiMeasurePreserving.ae_eq_comp hv] with a hB hp hf
  rw [hB, hp]
  change inner ℂ (B.conjugate a) (v (π a)) = _
  rw [show v (π a) = f (π a) from hf]
  simp only [RCLike.inner_apply', BoundedObservable.conjugate_apply]
  exact congrArg (· * f (π a)) (starRingEnd_self_apply (B a))

/-- A weak Koopman limit can be taken inside a joining integral with a fixed bounded factor. -/
theorem tendsto_integral_mul_translated (T : System G X)
    {μ : Measure A} [IsFiniteMeasure μ] {π : A → X}
    (hπ : MeasurePreserving π μ T.measure)
    (B : BoundedObservable A) (p : Ultrafilter G) (f : BoundedObservable X) :
    Tendsto (fun g => ∫ a, B a * f (T.act g (π a)) ∂μ) (p : Filter G)
      (𝓝 (∫ a, B a * T.ultrafilterTranslate p f (π a) ∂μ)) := by
  let d : Lp ℂ 2 T.measure →L[ℂ] Lp ℂ 2 μ :=
    (Lp.compMeasurePreservingₗᵢ ℂ π hπ).toContinuousLinearMap
  have h := tendsto_ultrafilterOperator_coeff T.koopmanRep p
    (d.adjoint (B.conjugate.l2 μ)) (f.l2 T.measure)
  simp only [ContinuousLinearMap.adjoint_inner_left] at h
  have hTranslate (g : G) :
      inner ℂ (B.conjugate.l2 μ) (d (T.koopmanRep g (f.l2 T.measure))) =
        ∫ a, B a * f (T.act g (π a)) ∂μ :=
    inner_pullback_observable hπ B (T.translated g f) (T.koopman_ae_observable g f)
  have hLimit :
      inner ℂ (B.conjugate.l2 μ) (d (ultrafilterOperator T.koopmanRep p (f.l2 T.measure))) =
        ∫ a, B a * T.ultrafilterTranslate p f (π a) ∂μ :=
    inner_pullback_observable hπ B (T.ultrafilterTranslate p f)
      (T.ultrafilterTranslate_ae p f).symm
  simpa only [hTranslate, hLimit] using h

/-- Complex conjugation commutes with the weak Koopman limits, up to null sets. -/
theorem ultrafilterTranslate_conjugate_ae (T : System G X) (p : Ultrafilter G)
    (f : BoundedObservable X) :
    T.ultrafilterTranslate p f.conjugate =ᵐ[T.measure]
      (T.ultrafilterTranslate p f).conjugate := by
  let u := T.ultrafilterTranslate p f.conjugate
  let v := (T.ultrafilterTranslate p f).conjugate
  have hTest (B : BoundedObservable X) :
      (∫ x, B x * u x ∂T.measure) = ∫ x, B x * v x ∂T.measure := by
    have h₁ := T.tendsto_integral_mul_translated (MeasurePreserving.id T.measure) B p f.conjugate
    have h₂ := T.tendsto_integral_mul_translated (MeasurePreserving.id T.measure) B.conjugate p f
    have hAct (g : G) :
        conj (∫ x, B.conjugate x * f (T.act g x) ∂T.measure) =
          ∫ x, B x * f.conjugate (T.act g x) ∂T.measure := by
      rw [← integral_conj]
      simp only [BoundedObservable.conjugate_apply, map_mul, starRingEnd_self_apply]
    have hLim :
        conj (∫ x, B.conjugate x * T.ultrafilterTranslate p f x ∂T.measure) =
          ∫ x, B x * v x ∂T.measure := by
      rw [← integral_conj]
      simp only [v, BoundedObservable.conjugate_apply, map_mul, starRingEnd_self_apply]
    exact tendsto_nhds_unique h₁ (by
      simpa only [Function.comp_def, id_eq, hAct, hLim] using
        (Complex.continuous_conj.tendsto _).comp h₂)
  let D := u.sub v
  have hu : Integrable (fun x => D.conjugate x * u x) T.measure :=
    (D.conjugate.mul u).integrable _
  have hv : Integrable (fun x => D.conjugate x * v x) T.measure :=
    (D.conjugate.mul v).integrable _
  have hInner : inner ℂ (D.l2 T.measure) (D.l2 T.measure) = 0 := by
    rw [D.inner_l2]
    change (∫ x, D.conjugate x * (u x - v x) ∂T.measure) = 0
    simp_rw [mul_sub]
    rw [integral_sub hu hv, hTest D.conjugate, sub_self]
  have hz : D.l2 T.measure = 0 := inner_self_eq_zero.mp hInner
  have hD := D.coe_l2 T.measure
  rw [hz] at hD
  filter_upwards [hD, Lp.coeFn_zero (E := ℂ) (p := 2) (μ := T.measure)] with x hx hzero
  exact sub_eq_zero.mp (hx.symm.trans hzero)

/-- Successive weak limits of the separate translate variables in a finite product. -/
theorem tendsto_integral_prod_translated (T : System G X)
    {μ : Measure A} [IsFiniteMeasure μ] {π : A → X}
    (hπ : MeasurePreserving π μ T.measure)
    {n : ℕ} (p : Fin n → Ultrafilter G) (f : Fin n → BoundedObservable X)
    (B : BoundedObservable A) :
    Tendsto (fun g : Fin n → G => ∫ a, B a * (∏ i, f i (T.act (g i) (π a))) ∂μ)
      (coordinateUltrafilter p : Filter _)
      (𝓝 (∫ a, B a * (∏ i, T.ultrafilterTranslate (p i) (f i) (π a)) ∂μ)) := by
  induction n generalizing B with
  | zero => simp
  | succ n ih =>
    let Bnext (g : G) := B.mul ((T.translated g (f 0)).comp π hπ.measurable)
    let Bouter := B.mul (BoundedObservable.prod Finset.univ (fun i : Fin n =>
      (T.ultrafilterTranslate (p i.succ) (f i.succ)).comp π hπ.measurable))
    have hInner (g₀ : G) := ih (Fin.tail p) (Fin.tail f) (Bnext g₀)
    have hOuter := T.tendsto_integral_mul_translated hπ Bouter (p 0) (f 0)
    have hInside (g₀ : G) :
        (∫ a, Bnext g₀ a *
          (∏ i : Fin n, T.ultrafilterTranslate (p i.succ) (f i.succ) (π a)) ∂μ) =
        ∫ a, Bouter a * f 0 (T.act g₀ (π a)) ∂μ := by
      apply integral_congr_ae
      refine Eventually.of_forall fun a => ?_
      simp only [Bnext, Bouter, BoundedObservable.mul_apply, BoundedObservable.comp_apply,
        BoundedObservable.prod_apply, System.translated_apply]
      ring
    have hInner' (g₀ : G) :
        Tendsto (fun g : Fin n → G => ∫ a, Bnext g₀ a *
          (∏ i : Fin n, f i.succ (T.act (g i) (π a))) ∂μ) (coordinateUltrafilter (Fin.tail p) : Filter _)
          (𝓝 (∫ a, Bouter a * f 0 (T.act g₀ (π a)) ∂μ)) := by
      simpa only [Fin.tail, hInside] using hInner g₀
    have h := tendsto_fubiniUltrafilter (f := fun v : G × (Fin n → G) =>
      ∫ a, Bnext v.1 a * (∏ i : Fin n, f i.succ (T.act (v.2 i) (π a))) ∂μ) hInner' hOuter
    rw [coordinateUltrafilter, Ultrafilter.coe_map, tendsto_map'_iff]
    have hTail : Fin.tail p = fun i : Fin n => p i.succ := rfl
    simpa only [Bnext, Bouter, BoundedObservable.mul_apply, BoundedObservable.comp_apply,
      BoundedObservable.prod_apply, System.translated_apply, Function.comp_def,
      Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, hTail, mul_left_comm, mul_comm, mul_assoc] using h

end System

section Lemma11

variable {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]

/-- Lemma 11, equation (25). The ultrafilter translates are bounded representatives of
the weak Koopman limits, and the mixing hypothesis is expressed in terms of bounded
observable correlations. -/
theorem integral_prod_ultrafilterTranslate_joining
    {T : System G X} {S : System G Y} {R : System G Z}
    {σ : Measure (X × Y)} {τ : Measure ((X × Y) × Z)}
    {hσ : IsJoining T S σ} (hτ : IsJoining hσ.system R τ)
    {U : Set (Ultrafilter G)} (hMix : HasMixingCorrelations R U) (hDisjoint : Disjoint S R)
    {n : ℕ} (p : Fin n → Ultrafilter G) (hp : ∀ i, p i ∈ U)
    (f : Fin n → BoundedObservable X) (F : BoundedObservable Y) (H : BoundedObservable Z) :
    (∫ w, H w.2 * F w.1.2 * (∏ i, T.ultrafilterTranslate (p i) (f i) w.1.1) ∂τ) =
      (∫ w, F w.2 * (∏ i, T.ultrafilterTranslate (p i) (f i) w.1) ∂σ) *
        ∫ z, H z ∂R.measure := by
  let := hσ.probability
  let := hτ.probability
  let B := (H.comp Prod.snd (measurable_snd (α := X × Y))).mul
    (F.comp (fun w : (X × Y) × Z => w.1.2) (measurable_snd.comp measurable_fst))
  have h₃ : Tendsto (joiningCorrelation₃ T τ f F H) (coordinateUltrafilter p : Filter _)
      (𝓝 (∫ w, H w.2 * F w.1.2 * (∏ i, T.ultrafilterTranslate (p i) (f i) w.1.1) ∂τ)) := by
    convert T.tendsto_integral_prod_translated (hσ.fst.comp hτ.fst) p f B using 1
    · funext g
      simp only [joiningCorrelation₃, B, BoundedObservable.mul_apply, BoundedObservable.comp_apply,
        Function.comp_def, mul_left_comm, mul_comm, mul_assoc]
    · rfl
  let B' := F.comp Prod.snd (measurable_snd (α := X))
  have h₂ : Tendsto (joiningCorrelation T σ f F) (coordinateUltrafilter p : Filter _)
      (𝓝 (∫ w, F w.2 * (∏ i, T.ultrafilterTranslate (p i) (f i) w.1) ∂σ)) := by
    convert T.tendsto_integral_prod_translated hσ.fst p f B' using 1
    · funext g
      simp only [joiningCorrelation, B', BoundedObservable.comp_apply, mul_comm]
    · rfl
  have hFactor := tendsto_joiningCorrelation₃ hτ hMix hDisjoint p hp f F H
  exact tendsto_nhds_unique h₃ (by simpa only [scalarUltralimit, h₂.limUnder_eq] using hFactor)

end Lemma11

end Mixing
end

/-! ## Mixing.GeneratedMultiplier -/

/-! # The multiplier theorem from the finite-product density criterion -/

section

open MeasureTheory Set
open scoped BigOperators

namespace Mixing

variable {G X Y Z : Type*} [CommGroup G]
variable [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- Lemma 11 for arbitrary L∞ classes. The occurrences of L∞ functions in the displayed
integrals use their bounded measurable representatives. -/
theorem lemma11
    {T : System G X} {S : System G Y} {R : System G Z}
    {σ : Measure (X × Y)} {τ : Measure ((X × Y) × Z)}
    {hσ : IsJoining T S σ} (hτ : IsJoining hσ.system R τ)
    {U : Set (Ultrafilter G)} (hMix : R.IsUMixing U) (hDisjoint : Disjoint S R)
    {n : ℕ} (p : Fin n → Ultrafilter G) (hp : ∀ i, p i ∈ U)
    (f : Fin n → Lp ℂ ⊤ T.measure) (F : Lp ℂ ⊤ S.measure) (H : Lp ℂ ⊤ R.measure) :
    (∫ w, BoundedObservable.ofLInf H w.2 * BoundedObservable.ofLInf F w.1.2 *
        (∏ i, T.ultrafilterTranslate (p i) (BoundedObservable.ofLInf (f i)) w.1.1) ∂τ) =
      (∫ w, BoundedObservable.ofLInf F w.2 *
        (∏ i, T.ultrafilterTranslate (p i) (BoundedObservable.ofLInf (f i)) w.1) ∂σ) *
        ∫ z, BoundedObservable.ofLInf H z ∂R.measure :=
  integral_prod_ultrafilterTranslate_joining hτ (System.hasMixingCorrelations hMix) hDisjoint p hp
    (fun i => BoundedObservable.ofLInf (f i)) (BoundedObservable.ofLInf F)
      (BoundedObservable.ofLInf H)

namespace System

/-- A finite product of ultrafilter translates of bounded observables. -/
noncomputable def ultrafilterProduct (T : System G X) {n : ℕ}
    (p : Fin n → Ultrafilter G) (f : Fin n → BoundedObservable X) :
    BoundedObservable X :=
  BoundedObservable.prod Finset.univ (fun i => T.ultrafilterTranslate (p i) (f i))

/-- The finite products attached to a family of ultrafilters, viewed in complex L². -/
def generatedProducts (T : System G X) (U : Set (Ultrafilter G)) :
    Set (Lp ℂ 2 T.measure) :=
  {v | ∃ (n : ℕ) (p : Fin n → Ultrafilter G) (f : Fin n → BoundedObservable X),
    (∀ i, p i ∈ U) ∧ v = (T.ultrafilterProduct p f).l2 T.measure}

/-- The L² density formulation of U-generation by finite products. -/
def IsUGenerated (T : System G X) (U : Set (Ultrafilter G)) : Prop :=
  Dense (Submodule.span ℂ (T.generatedProducts U) : Set (Lp ℂ 2 T.measure))

/-- Hilbert generation of the full Koopman representation implies generation by
products of bounded observables. Single-factor products already have dense span. -/
theorem isUGenerated_of_koopmanIsUGenerated (T : System G X) (U : Set (Ultrafilter G))
    (hGen : Mixing.IsUGenerated T.koopmanRep U) : T.IsUGenerated U := by
  let M := (Submodule.span ℂ (T.generatedProducts U)).topologicalClosure
  have hM : IsClosed (M : Set (Lp ℂ 2 T.measure)) :=
    (Submodule.span ℂ (T.generatedProducts U)).isClosed_topologicalClosure
  have hProduct (p : Ultrafilter G) (hp : p ∈ U) (f : BoundedObservable X) :
      ultrafilterOperator T.koopmanRep p (f.l2 T.measure) ∈ T.generatedProducts U := by
    refine ⟨1, fun _ => p, fun _ => f, fun _ => hp, ?_⟩
    rw [← T.l2_ultrafilterTranslate p f]
    apply Lp.ext
    filter_upwards [(T.ultrafilterTranslate p f).coe_l2 T.measure,
      (T.ultrafilterProduct (fun _ : Fin 1 => p) (fun _ => f)).coe_l2 T.measure] with x h₁ h₂
    rw [h₁, h₂]
    simp [ultrafilterProduct]
  have hRange (p : Ultrafilter G) (hp : p ∈ U) (v : Lp ℂ 2 T.measure) :
      ultrafilterOperator T.koopmanRep p v ∈ M := by
    let Q := ultrafilterOperator T.koopmanRep p
    have hDense : Dense (range (fun f : BoundedObservable X => f.l2 T.measure)) :=
      BoundedObservable.denseRange_l2 T.measure
    have hR : range (fun f : BoundedObservable X => f.l2 T.measure) ⊆ Q ⁻¹' (M : Set _) := by
      rintro _ ⟨f, rfl⟩
      exact (Submodule.span ℂ (T.generatedProducts U)).le_topologicalClosure
        (Submodule.subset_span (hProduct p hp f))
    have hAll := closure_minimal hR (hM.preimage Q.continuous)
    rw [hDense.closure_eq] at hAll
    exact hAll (Set.mem_univ v)
  have hSpan :
      Submodule.span ℂ (⋃ p : U, ((ultrafilterOperator T.koopmanRep p).range :
        Set (Lp ℂ 2 T.measure))) ≤ M := by
    apply Submodule.span_le.mpr
    intro v hv
    rcases Set.mem_iUnion.mp hv with ⟨p, w, rfl⟩
    exact hRange p p.property w
  have hTop := Submodule.topologicalClosure_minimal _ hSpan hM
  change _ = ⊤ at hGen
  rw [hGen] at hTop
  exact Submodule.dense_iff_topologicalClosure_eq_top.mpr (top_unique hTop)

end System

private theorem joining_integral_factorization_of_generated
    {T : System G X} {S : System G Y} {R : System G Z}
    {σ : Measure (X × Y)} {τ : Measure ((X × Y) × Z)}
    {hσ : IsJoining T S σ} (hτ : IsJoining hσ.system R τ)
    {U : Set (Ultrafilter G)} (hGen : T.IsUGenerated U)
    (hMix : HasMixingCorrelations R U) (hDisjoint : Disjoint S R)
    (f : BoundedObservable X) (F : BoundedObservable Y) (H : BoundedObservable Z) :
    (∫ w, H w.2 * F w.1.2 * f w.1.1 ∂τ) =
      (∫ w, F w.2 * f w.1 ∂σ) * ∫ z, H z ∂R.measure := by
  let := hσ.probability
  let := hτ.probability
  let W₃ := (H.comp Prod.snd (measurable_snd (α := X × Y))).mul
    (F.comp (fun w : (X × Y) × Z => w.1.2) (measurable_snd.comp measurable_fst))
  let W₂ := F.comp Prod.snd (measurable_snd (α := X))
  let d₃ : Lp ℂ 2 T.measure →L[ℂ] Lp ℂ 2 τ :=
    (Lp.compMeasurePreservingₗᵢ ℂ _ (hσ.fst.comp hτ.fst)).toContinuousLinearMap
  let d₂ : Lp ℂ 2 T.measure →L[ℂ] Lp ℂ 2 σ :=
    (Lp.compMeasurePreservingₗᵢ ℂ _ hσ.fst).toContinuousLinearMap
  let v₃ := d₃.adjoint (W₃.conjugate.l2 τ)
  let v₂ := d₂.adjoint (W₂.conjugate.l2 σ)
  let c := ∫ z, H z ∂R.measure
  let Ψ : Lp ℂ 2 T.measure →L[ℂ] ℂ := InnerProductSpace.toDual ℂ _ v₃ -
    c • InnerProductSpace.toDual ℂ _ v₂
  have hEval (b : BoundedObservable X) :
      Ψ (b.l2 T.measure) =
        (∫ w, H w.2 * F w.1.2 * b w.1.1 ∂τ) - (∫ w, F w.2 * b w.1 ∂σ) * c := by
    change inner ℂ v₃ (b.l2 T.measure) - c * inner ℂ v₂ (b.l2 T.measure) = _
    rw [show v₃ = d₃.adjoint (W₃.conjugate.l2 τ) from rfl,
      show v₂ = d₂.adjoint (W₂.conjugate.l2 σ) from rfl,
      ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
    have h₃ := System.inner_pullback_observable (hσ.fst.comp hτ.fst) W₃ b (b.coe_l2 T.measure)
    have h₂ := System.inner_pullback_observable hσ.fst W₂ b (b.coe_l2 T.measure)
    change inner ℂ (W₃.conjugate.l2 τ) (d₃ (b.l2 T.measure)) = _ at h₃
    change inner ℂ (W₂.conjugate.l2 σ) (d₂ (b.l2 T.measure)) = _ at h₂
    rw [h₃, h₂, mul_comm c]
    rfl
  have hSpan : Submodule.span ℂ (T.generatedProducts U) ≤ Ψ.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n, p, obs, hp, rfl⟩
    change Ψ ((T.ultrafilterProduct p obs).l2 T.measure) = 0
    rw [hEval]
    apply sub_eq_zero.mpr
    exact integral_prod_ultrafilterTranslate_joining hτ hMix hDisjoint p hp obs F H
  have hKer : IsClosed (Ψ.ker : Set (Lp ℂ 2 T.measure)) := Ψ.isClosed_ker
  have hClosed := closure_minimal (show
    (Submodule.span ℂ (T.generatedProducts U) : Set (Lp ℂ 2 T.measure)) ⊆ _ from hSpan) hKer
  have hDense : Dense (Submodule.span ℂ (T.generatedProducts U) : Set (Lp ℂ 2 T.measure)) := hGen
  rw [hDense.closure_eq] at hClosed
  have hZero : Ψ (f.l2 T.measure) = 0 := hClosed (Set.mem_univ _)
  rw [hEval] at hZero
  exact sub_eq_zero.mp hZero

private noncomputable def indicatorOne {B : Type*} [MeasurableSpace B]
    (s : Set B) (hs : MeasurableSet s) : BoundedObservable B where
  toFun := s.indicator (fun _ => 1)
  measurable := measurable_const.indicator hs
  bound := 1
  bound_nonneg := zero_le_one
  norm_le x := by
    classical
    by_cases hx : x ∈ s <;> simp [hx]

/-- Triple products of bounded observables determine whether a joining is the product. -/
theorem joining_eq_prod_of_integrals {σ : Measure (X × Y)} {ρ : Measure Z}
    {τ : Measure ((X × Y) × Z)} [IsFiniteMeasure σ] [IsFiniteMeasure ρ] [IsFiniteMeasure τ]
    (h : ∀ (f : BoundedObservable X) (F : BoundedObservable Y) (H : BoundedObservable Z),
      (∫ w, H w.2 * F w.1.2 * f w.1.1 ∂τ) =
        (∫ w, F w.2 * f w.1 ∂σ) * ∫ z, H z ∂ρ) :
    τ = σ.prod ρ := by
  apply Measure.ext_prod₃_iff'.2
  intro s t u hs ht hu
  classical
  have hId₃ :
      (fun w : (X × Y) × Z => indicatorOne u hu w.2 *
        indicatorOne t ht w.1.2 * indicatorOne s hs w.1.1) =
      ((s ×ˢ t) ×ˢ u).indicator (fun _ => (1 : ℂ)) := by
    funext w
    change (u.indicator (fun _ => (1 : ℂ)) w.2) * (t.indicator (fun _ => (1 : ℂ)) w.1.2) *
      (s.indicator (fun _ => (1 : ℂ)) w.1.1) =
      ((s ×ˢ t) ×ˢ u).indicator (fun _ => (1 : ℂ)) w
    by_cases h₁ : w.1.1 ∈ s <;> by_cases h₂ : w.1.2 ∈ t <;>
      by_cases h₃ : w.2 ∈ u <;> simp [h₁, h₂, h₃]
  have hId₂ :
      (fun w : X × Y => indicatorOne t ht w.2 * indicatorOne s hs w.1) =
      (s ×ˢ t).indicator (fun _ => (1 : ℂ)) := by
    funext w
    change (t.indicator (fun _ => (1 : ℂ)) w.2) * (s.indicator (fun _ => (1 : ℂ)) w.1) = _
    by_cases h₁ : w.1 ∈ s <;> by_cases h₂ : w.2 ∈ t <;> simp [h₁, h₂]
  have hId₁ : (fun z => indicatorOne u hu z) = u.indicator (fun _ => (1 : ℂ)) := rfl
  have hEq := h (indicatorOne s hs) (indicatorOne t ht) (indicatorOne u hu)
  rw [hId₃, hId₂, hId₁, integral_indicator_const _ ((hs.prod ht).prod hu),
    integral_indicator_const _ (hs.prod ht), integral_indicator_const _ hu] at hEq
  have hRe := congrArg Complex.re hEq
  simp only [Complex.real_smul, mul_one, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero] at hRe
  have hReal : (τ ((s ×ˢ t) ×ˢ u)).toReal = ((σ.prod ρ) ((s ×ˢ t) ×ˢ u)).toReal := by
    rw [Measure.prod_prod, ENNReal.toReal_mul]
    exact hRe
  simpa only [ENNReal.ofReal_toReal (measure_ne_top _ _)] using congrArg ENNReal.ofReal hReal

/-- Every joining of the generated system with a system disjoint from the mixing system
is disjoint from that mixing system. This is the multiplier conclusion of Theorem 6.3,
with U-generation expressed by L² density of finite products. -/
theorem System.disjoint_joining_of_isUGenerated
    {T : System G X} {S : System G Y} {R : System G Z}
    {σ : Measure (X × Y)} (hσ : IsJoining T S σ)
    {U : Set (Ultrafilter G)} (hGen : T.IsUGenerated U)
    (hMix : R.IsUMixing U) (hDisjoint : Disjoint S R) :
    Disjoint hσ.system R := by
  intro τ hτ
  let := hσ.probability
  let := hτ.probability
  exact joining_eq_prod_of_integrals
    (joining_integral_factorization_of_generated hτ hGen (System.hasMixingCorrelations hMix) hDisjoint)

/-- The disjointness consequence of the multiplier theorem, obtained with a one-point
auxiliary system. This is (iii) to (ii) in Theorem 1.3 under the L² generation criterion. -/
theorem System.disjoint_of_isUGenerated
    {T : System G X} {R : System G Z} {U : Set (Ultrafilter G)}
    (hGen : T.IsUGenerated U) (hMix : R.IsUMixing U) : Disjoint T R := by
  let : MeasurableSpace Unit := ⊤
  let ν := T.measure.map (fun _ => ())
  have hν : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff
    (measurable_const (a := ())).aemeasurable).2 T.probability
  let S : System G Unit :=
    ⟨ν, hν, fun _ => id, rfl, fun _ _ => rfl, fun _ => MeasurePreserving.id ν⟩
  have hS : Disjoint S R := by
    intro ξ hξ
    let := hξ.probability
    apply Measure.ext_prod
    intro s t hs ht
    by_cases h : () ∈ s
    · have he : s = univ := Set.eq_univ_of_forall fun x => by cases x; exact h
      rw [he, Measure.prod_prod, measure_univ, one_mul]
      have he' : (univ : Set Unit) ×ˢ t = Prod.snd ⁻¹' t := by ext x; simp
      rw [he']
      exact hξ.snd.measure_preimage ht.nullMeasurableSet
    · have he : s = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x => by cases x; exact h
      simp [he]
  let f : FactorMap T S := ⟨fun _ => (), ⟨measurable_const, rfl⟩, fun _ => rfl⟩
  let σ := T.measure.map (fun x => (x, ()))
  let hσ : IsJoining T S σ := f.graph_isJoining
  let i : FactorMap T hσ.system :=
    ⟨fun x => (x, ()), ⟨measurable_id.prodMk measurable_const, rfl⟩, fun _ => rfl⟩
  let idR : FactorMap R R := ⟨id, MeasurePreserving.id _, fun _ => rfl⟩
  intro η hη
  let j := Prod.map i.toFun idR.toFun
  have hj : Measurable j := i.preserves.measurable.prodMap idR.preserves.measurable
  let k : ((X × Unit) × Z) → X × Z := Prod.map Prod.fst id
  have hk : Measurable k := measurable_fst.prodMap measurable_id
  have hτ : IsJoining hσ.system R (η.map j) := hη.map i idR
  have he := System.disjoint_joining_of_isUGenerated hσ hGen hMix hS _ hτ
  calc
    η = (η.map j).map k := by rw [Measure.map_map hk hj]; exact Measure.map_id.symm
    _ = (σ.prod R.measure).map k := congrArg (Measure.map k) he
    _ = T.measure.prod R.measure := (hσ.fst.prod (MeasurePreserving.id R.measure)).map_eq

/-- Swapping the coordinates gives a joining of the swapped systems. -/
theorem IsJoining.swap {T : System G X} {R : System G Z}
    {ξ : Measure (Z × X)} (hξ : IsJoining R T ξ) : IsJoining T R (ξ.map Prod.swap) := by
  refine ⟨(Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 hξ.probability,
    ⟨measurable_fst, ?_⟩, ⟨measurable_snd, ?_⟩, fun g => ⟨?_, ?_⟩⟩
  · rw [Measure.map_map measurable_fst measurable_swap]
    exact hξ.snd.map_eq
  · rw [Measure.map_map measurable_snd measurable_swap]
    exact hξ.fst.map_eq
  · exact (T.preserves g).measurable.prodMap (R.preserves g).measurable
  · have hact : Measurable (T.prodAct R g) :=
      (T.preserves g).measurable.prodMap (R.preserves g).measurable
    have he : T.prodAct R g ∘ Prod.swap = Prod.swap ∘ R.prodAct T g := rfl
    rw [Measure.map_map hact measurable_swap, he,
      ← Measure.map_map measurable_swap (hξ.invariant g).measurable, (hξ.invariant g).map_eq]

/-- Disjointness is symmetric. -/
theorem Disjoint.symm {T : System G X} {R : System G Z} (hd : Disjoint T R) :
    Disjoint R T := by
  intro ξ hξ
  have he := hd _ hξ.swap
  calc
    ξ = (ξ.map Prod.swap).map Prod.swap := by
      rw [Measure.map_map measurable_swap measurable_swap]
      exact Measure.map_id.symm
    _ = (T.measure.prod R.measure).map Prod.swap := congrArg (Measure.map Prod.swap) he
    _ = R.measure.prod T.measure := Measure.prod_swap

/-- Theorem 1.3, (iii) implies (ii), under the L² finite-product generation criterion. -/
theorem theorem1_3_iii_ii (R : System G Z) (U : Set (Ultrafilter G)) (hMix : R.IsUMixing U)
    (T : System G X) (hGen : T.IsUGenerated U) : Disjoint R T :=
  (System.disjoint_of_isUGenerated hGen hMix).symm

end Mixing
end

/-! ## Mixing.GeneratedClosure -/

/-! # The closed span of products of ultrafilter translates -/

section

open Filter MeasureTheory Set
open scoped BigOperators ComplexConjugate Topology

namespace Mixing

variable {G X : Type*} [CommGroup G] [MeasurableSpace X]

namespace BoundedObservable

theorem l2_eq_of_ae_eq {μ : Measure X} [IsFiniteMeasure μ] {f g : BoundedObservable X}
    (h : f =ᵐ[μ] g) : f.l2 μ = g.l2 μ :=
  Lp.ext ((f.coe_l2 μ).trans (h.trans (g.coe_l2 μ).symm))

/-- Sums of bounded measurable functions. -/
def add (f g : BoundedObservable X) : BoundedObservable X where
  toFun x := f x + g x
  measurable := f.measurable.add g.measurable
  bound := f.bound + g.bound
  bound_nonneg := add_nonneg f.bound_nonneg g.bound_nonneg
  norm_le x := (norm_add_le _ _).trans (add_le_add (f.norm_le x) (g.norm_le x))

@[simp] theorem add_apply (f g : BoundedObservable X) (x : X) : f.add g x = f x + g x := rfl

theorem l2_add (f g : BoundedObservable X) (μ : Measure X) [IsFiniteMeasure μ] :
    (f.add g).l2 μ = f.l2 μ + g.l2 μ := by
  apply Lp.ext
  filter_upwards [(f.add g).coe_l2 μ, f.coe_l2 μ, g.coe_l2 μ,
    Lp.coeFn_add (f.l2 μ) (g.l2 μ)] with x hfg hf hg hAdd
  rw [hfg, hAdd, Pi.add_apply, hf, hg, add_apply]

theorem l2_sub (f g : BoundedObservable X) (μ : Measure X) [IsFiniteMeasure μ] :
    (f.sub g).l2 μ = f.l2 μ - g.l2 μ := by
  apply Lp.ext
  filter_upwards [(f.sub g).coe_l2 μ, f.coe_l2 μ, g.coe_l2 μ,
    Lp.coeFn_sub (f.l2 μ) (g.l2 μ)] with x hfg hf hg hSub
  rw [hfg, hSub, Pi.sub_apply, hf, hg, sub_apply]

theorem l2_const_mul (c : ℂ) (f : BoundedObservable X) (μ : Measure X) [IsFiniteMeasure μ] :
    ((const c).mul f).l2 μ = c • f.l2 μ := by
  apply Lp.ext
  filter_upwards [((const c).mul f).coe_l2 μ, f.coe_l2 μ,
    Lp.coeFn_smul c (f.l2 μ)] with x hcf hf hs
  rw [hcf, hs, Pi.smul_apply, hf, mul_apply, const_apply, smul_eq_mul]

/-- Pointwise multiplication by a bounded observable is a bounded linear map on L². -/
noncomputable def mulL2 (f : BoundedObservable X) (μ : Measure X) [IsFiniteMeasure μ] :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL μ ⊤ 2 2 ((f.memLp μ ⊤).toLp f)

theorem mulL2_l2 (f g : BoundedObservable X) (μ : Measure X) [IsFiniteMeasure μ] :
    f.mulL2 μ (g.l2 μ) = (f.mul g).l2 μ := by
  apply Lp.ext
  have hMul := (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2)
    ((f.memLp μ ⊤).toLp f) (g.l2 μ)
  change f.mulL2 μ (g.l2 μ) =ᵐ[μ] _ at hMul
  filter_upwards [hMul, (f.memLp μ ⊤).coeFn_toLp, g.coe_l2 μ, (f.mul g).coe_l2 μ]
    with x hM hf hg hfg
  rw [hM, hfg, hf, hg]
  rfl

theorem norm_l2_sq (f : BoundedObservable X) (μ : Measure X) [IsFiniteMeasure μ] :
    ‖f.l2 μ‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have hi := f.inner_l2 f μ
  have hf : Integrable (fun x => conj (f x) * f x) μ :=
    (f.conjugate.mul f).integrable μ
  have hr := congrArg Complex.re hi
  change RCLike.re (inner ℂ (f.l2 μ) (f.l2 μ)) =
    RCLike.re (∫ x, conj (f x) * f x ∂μ) at hr
  rw [← integral_re hf, inner_self_eq_norm_sq] at hr
  refine hr.trans (integral_congr_ae (Eventually.of_forall fun x => ?_))
  change RCLike.re (conj (f x) * f x) = ‖f x‖ ^ 2
  rw [← RCLike.inner_apply', inner_self_eq_norm_sq]

/-- Uniformly bounded almost-everywhere convergence implies L² convergence. -/
theorem tendsto_l2_of_ae_tendsto (μ : Measure X) [IsFiniteMeasure μ]
    (f : ℕ → BoundedObservable X) (g : BoundedObservable X)
    {C : ℝ} (hC : ∀ n x, ‖f n x‖ ≤ C)
    (hfg : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    Tendsto (fun n => (f n).l2 μ) atTop (𝓝 (g.l2 μ)) := by
  have hDom (n : ℕ) (x : X) : ‖‖f n x - g x‖ ^ 2‖ ≤ (C + g.bound) ^ 2 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((norm_sub_le _ _).trans (add_le_add (hC n x) (g.norm_le x))) _
  have hn : Tendsto (fun n => ∫ x, ‖f n x - g x‖ ^ 2 ∂μ) atTop (𝓝 (∫ _ : X, (0 : ℝ) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (C + g.bound) ^ 2)
    · exact fun n => (((f n).measurable.sub g.measurable).norm.pow_const _).aestronglyMeasurable
    · exact integrable_const _
    · exact fun n => Eventually.of_forall (hDom n)
    · exact hfg.mono fun x hx => by
        simpa using (hx.sub (tendsto_const_nhds (x := g x))).norm.pow 2
  have hn' : Tendsto (fun n => ‖(f n).l2 μ - g.l2 μ‖ ^ 2) atTop (𝓝 0) := by
    simpa only [← l2_sub, norm_l2_sq, sub_apply, integral_zero] using hn
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto _).comp hn'

end BoundedObservable

namespace System

/-- The closed linear span of all finite products of ultrafilter translates. -/
noncomputable def generatedProductsClosure (T : System G X) (U : Set (Ultrafilter G)) :
    Submodule ℂ (Lp ℂ 2 T.measure) :=
  (Submodule.span ℂ (T.generatedProducts U)).topologicalClosure

theorem isClosed_generatedProductsClosure (T : System G X) (U : Set (Ultrafilter G)) :
    IsClosed (T.generatedProductsClosure U : Set (Lp ℂ 2 T.measure)) :=
  (Submodule.span ℂ (T.generatedProducts U)).isClosed_topologicalClosure

theorem ultrafilterProduct_mem_generatedProductsClosure (T : System G X) (U : Set (Ultrafilter G))
    {n : ℕ} (p : Fin n → Ultrafilter G) (hp : ∀ i, p i ∈ U)
    (f : Fin n → BoundedObservable X) :
    (T.ultrafilterProduct p f).l2 T.measure ∈ T.generatedProductsClosure U :=
  (Submodule.span ℂ (T.generatedProducts U)).le_topologicalClosure
    (Submodule.subset_span ⟨n, p, f, hp, rfl⟩)

theorem const_mem_generatedProductsClosure (T : System G X) (U : Set (Ultrafilter G)) (c : ℂ) :
    (BoundedObservable.const c).l2 T.measure ∈ T.generatedProductsClosure U := by
  let p : Fin 0 → Ultrafilter G := Fin.elim0
  let f : Fin 0 → BoundedObservable X := Fin.elim0
  have h := (T.generatedProductsClosure U).smul_mem c
    (T.ultrafilterProduct_mem_generatedProductsClosure U p (fun i => Fin.elim0 i) f)
  rw [← BoundedObservable.l2_const_mul] at h
  convert h using 1
  apply BoundedObservable.l2_eq_of_ae_eq
  exact Eventually.of_forall fun x => by simp [ultrafilterProduct]

theorem ultrafilterTranslate_mem_generatedProductsClosure (T : System G X)
    (U : Set (Ultrafilter G)) {p : Ultrafilter G} (hp : p ∈ U) (f : BoundedObservable X) :
    (T.ultrafilterTranslate p f).l2 T.measure ∈ T.generatedProductsClosure U := by
  have h := T.ultrafilterProduct_mem_generatedProductsClosure U
    (n := 1) (fun _ => p) (fun _ => hp) (fun _ => f)
  convert h using 1
  apply BoundedObservable.l2_eq_of_ae_eq
  exact Eventually.of_forall fun x => by simp [ultrafilterProduct]

private theorem gen_product_mul (T : System G X) (U : Set (Ultrafilter G))
    {n k : ℕ} (p : Fin n → Ultrafilter G) (q : Fin k → Ultrafilter G)
    (hp : ∀ i, p i ∈ U) (hq : ∀ i, q i ∈ U)
    (f : Fin n → BoundedObservable X) (g : Fin k → BoundedObservable X) :
    ((T.ultrafilterProduct p f).mul (T.ultrafilterProduct q g)).l2 T.measure ∈
      T.generatedProducts U := by
  refine ⟨n + k, Fin.addCases p q, Fin.addCases f g, ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [Fin.addCases_left] using hp j
    · simpa only [Fin.addCases_right] using hq j
  · apply BoundedObservable.l2_eq_of_ae_eq
    exact Eventually.of_forall fun x => by
      simp only [ultrafilterProduct, BoundedObservable.mul_apply, BoundedObservable.prod_apply,
        Fin.prod_univ_add, Fin.addCases_left, Fin.addCases_right]

private theorem mulL2_mem_of_maps_products (T : System G X) (U : Set (Ultrafilter G))
    (f : BoundedObservable X)
    (h : MapsTo (f.mulL2 T.measure) (T.generatedProducts U)
      (T.generatedProductsClosure U : Set _)) :
    MapsTo (f.mulL2 T.measure) (T.generatedProductsClosure U : Set _)
      (T.generatedProductsClosure U : Set _) := by
  let M := T.generatedProductsClosure U
  let L := f.mulL2 T.measure
  have hSpan : Submodule.span ℂ (T.generatedProducts U) ≤ M.comap (L : _ →ₗ[ℂ] _) :=
    Submodule.span_le.mpr h
  exact closure_minimal hSpan ((T.isClosed_generatedProductsClosure U).preimage L.continuous)

theorem mul_mem_generatedProductsClosure (T : System G X) (U : Set (Ultrafilter G))
    (f g : BoundedObservable X)
    (hf : f.l2 T.measure ∈ T.generatedProductsClosure U)
    (hg : g.l2 T.measure ∈ T.generatedProductsClosure U) :
    (f.mul g).l2 T.measure ∈ T.generatedProductsClosure U := by
  have hGen (n : ℕ) (p : Fin n → Ultrafilter G) (hp : ∀ i, p i ∈ U)
      (b : Fin n → BoundedObservable X) :
      MapsTo ((T.ultrafilterProduct p b).mulL2 T.measure) (T.generatedProductsClosure U : Set _)
        (T.generatedProductsClosure U : Set _) := by
    apply T.mulL2_mem_of_maps_products U
    rintro _ ⟨k, q, c, hq, rfl⟩
    rw [BoundedObservable.mulL2_l2]
    exact (Submodule.span ℂ (T.generatedProducts U)).le_topologicalClosure
      (Submodule.subset_span (T.gen_product_mul U p q hp hq b c))
  rw [← BoundedObservable.mulL2_l2]
  apply T.mulL2_mem_of_maps_products U f _ hg
  rintro _ ⟨n, p, b, hp, rfl⟩
  have h := hGen n p hp b hf
  rw [BoundedObservable.mulL2_l2] at h ⊢
  convert h using 1
  apply BoundedObservable.l2_eq_of_ae_eq
  exact Eventually.of_forall fun _ => mul_comm _ _

end System

end Mixing
end

/-! ## Mixing.GeneratedFunctional -/

/-! # Bounded function calculus in the generated product span -/

section

open Filter MeasureTheory Set
open scoped BigOperators ComplexConjugate Topology

namespace Mixing

variable {G X : Type*} [CommGroup G] [MeasurableSpace X]

/-- A function has a bounded representative in the product span closure. -/
def HasGeneratedRepresentative (T : System G X) (U : Set (Ultrafilter G)) (f : X → ℂ) : Prop :=
  ∃ b : BoundedObservable X, (b : X → ℂ) = f ∧ b.l2 T.measure ∈ T.generatedProductsClosure U

namespace HasGeneratedRepresentative

variable {T : System G X} {U : Set (Ultrafilter G)} {f g : X → ℂ}

theorem of_observable (b : BoundedObservable X) (h : b.l2 T.measure ∈ T.generatedProductsClosure U) :
    HasGeneratedRepresentative T U b :=
  ⟨b, rfl, h⟩

theorem const (c : ℂ) : HasGeneratedRepresentative T U (fun _ => c) :=
  ⟨BoundedObservable.const c, rfl, T.const_mem_generatedProductsClosure U c⟩

theorem add (hf : HasGeneratedRepresentative T U f) (hg : HasGeneratedRepresentative T U g) :
    HasGeneratedRepresentative T U (fun x => f x + g x) := by
  obtain ⟨u, hu, hU⟩ := hf
  obtain ⟨v, hv, hV⟩ := hg
  refine ⟨u.add v, ?_, ?_⟩
  · funext x
    change u x + v x = _
    rw [congrFun hu x, congrFun hv x]
  · rw [BoundedObservable.l2_add]
    exact (T.generatedProductsClosure U).add_mem hU hV

theorem sub (hf : HasGeneratedRepresentative T U f) (hg : HasGeneratedRepresentative T U g) :
    HasGeneratedRepresentative T U (fun x => f x - g x) := by
  obtain ⟨u, hu, hU⟩ := hf
  obtain ⟨v, hv, hV⟩ := hg
  refine ⟨u.sub v, ?_, ?_⟩
  · funext x
    change u x - v x = _
    rw [congrFun hu x, congrFun hv x]
  · rw [BoundedObservable.l2_sub]
    exact (T.generatedProductsClosure U).sub_mem hU hV

theorem mul (hf : HasGeneratedRepresentative T U f) (hg : HasGeneratedRepresentative T U g) :
    HasGeneratedRepresentative T U (fun x => f x * g x) := by
  obtain ⟨u, hu, hU⟩ := hf
  obtain ⟨v, hv, hV⟩ := hg
  refine ⟨u.mul v, ?_, T.mul_mem_generatedProductsClosure U u v hU hV⟩
  funext x
  change u x * v x = _
  rw [congrFun hu x, congrFun hv x]

theorem pow (hf : HasGeneratedRepresentative T U f) (n : ℕ) :
    HasGeneratedRepresentative T U (fun x => f x ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using (const (T := T) (U := U) 1)
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem ae_eq (hf : HasGeneratedRepresentative T U f) (g : BoundedObservable X)
    (he : f =ᵐ[T.measure] g) : HasGeneratedRepresentative T U g := by
  obtain ⟨b, hb, hm⟩ := hf
  refine ⟨g, rfl, ?_⟩
  rw [← BoundedObservable.l2_eq_of_ae_eq (show (b : X → ℂ) =ᵐ[T.measure] g from hb ▸ he)]
  exact hm

/-- A uniformly bounded a.e. limit stays in the span closure. -/
theorem of_ae_tendsto {f : ℕ → X → ℂ} (g : BoundedObservable X)
    (hf : ∀ n, HasGeneratedRepresentative T U (f n)) {C : ℝ}
    (hC : ∀ n x, ‖f n x‖ ≤ C)
    (hLim : ∀ᵐ x ∂T.measure, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    HasGeneratedRepresentative T U g := by
  choose b hb hMem using hf
  have hBound (n : ℕ) (x : X) : ‖b n x‖ ≤ C := by simpa only [hb n] using hC n x
  have hTendsto : ∀ᵐ x ∂T.measure, Tendsto (fun n => b n x) atTop (𝓝 (g x)) := by
    simpa only [hb] using hLim
  exact of_observable g <| (T.isClosed_generatedProductsClosure U).mem_of_tendsto
    (BoundedObservable.tendsto_l2_of_ae_tendsto T.measure b g hBound hTendsto)
    (Eventually.of_forall hMem)

theorem eval_polynomial {u : X → ℝ}
    (hu : HasGeneratedRepresentative T U (fun x => (u x : ℂ))) (p : Polynomial ℝ) :
    HasGeneratedRepresentative T U (fun x => Complex.ofReal (p.eval (u x))) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval_add, Complex.ofReal_add] using hp.add hq
  | monomial n c =>
    simpa only [Polynomial.eval_monomial, Complex.ofReal_mul, Complex.ofReal_pow] using
      (const (T := T) (U := U) (c : ℂ)).mul (hu.pow n)

/-- Applying a bounded continuous real function to a bounded real observable preserves
membership in the product span closure. -/
theorem continuous_real {u : X → ℝ}
    (hu : HasGeneratedRepresentative T U (fun x => (u x : ℂ)))
    (huMeas : Measurable u) {M : ℝ} (huBound : ∀ x, |u x| ≤ M)
    (ψ : ℝ → ℝ) (hψ : Continuous ψ) {C : ℝ}
    (hC₀ : 0 ≤ C) (hC : ∀ k, |ψ k| ≤ C) :
    HasGeneratedRepresentative T U (fun x => (ψ (u x) : ℂ)) := by
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hεpos (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hεle (n : ℕ) : ε n ≤ 1 := by
    exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  choose p hp using fun n => exists_polynomial_near_of_continuousOn (-M) M ψ
    hψ.continuousOn (ε n) (hεpos n)
  let v (n : ℕ) (x : X) : ℂ := Complex.ofReal ((p n).eval (u x))
  let b : BoundedObservable X :=
    ⟨fun x => ψ (u x), Complex.continuous_ofReal.measurable.comp (hψ.measurable.comp huMeas),
      C, hC₀, fun x => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hC (u x)⟩
  have hApprox (n : ℕ) (x : X) : |(p n).eval (u x) - ψ (u x)| < ε n :=
    hp n (u x) (abs_le.mp (huBound x))
  have hBound (n : ℕ) (x : X) : ‖v n x‖ ≤ C + 1 := by
    change ‖Complex.ofReal ((p n).eval (u x))‖ ≤ C + 1
    rw [Complex.norm_real, Real.norm_eq_abs]
    calc
      _ = |(p n).eval (u x) - ψ (u x) + ψ (u x)| := by rw [sub_add_cancel]
      _ ≤ |(p n).eval (u x) - ψ (u x)| + |ψ (u x)| := abs_add_le _ _
      _ ≤ C + 1 := by linarith [hApprox n x, hεle n, hC (u x)]
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hPoint (x : X) : Tendsto (fun n => v n x) atTop (𝓝 (b x)) := by
    have hReal : Tendsto (fun n => (p n).eval (u x)) atTop (𝓝 (ψ (u x))) := by
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hε
      simpa only [Real.norm_eq_abs] using (hApprox n x).le
    exact (Complex.continuous_ofReal.tendsto _).comp hReal
  exact of_ae_tendsto b (fun n => eval_polynomial hu (p n)) hBound (Eventually.of_forall hPoint)

end HasGeneratedRepresentative

namespace System

theorem hasGeneratedRepresentative_ultrafilterTranslate_re (T : System G X)
    (U : Set (Ultrafilter G)) {p : Ultrafilter G} (hp : p ∈ U) (f : BoundedObservable X) :
    HasGeneratedRepresentative T U (fun x => ((T.ultrafilterTranslate p f x).re : ℂ)) := by
  let o := T.ultrafilterTranslate p f
  have ho : HasGeneratedRepresentative T U o :=
    .of_observable o (T.ultrafilterTranslate_mem_generatedProductsClosure U hp f)
  have hoc : HasGeneratedRepresentative T U (T.ultrafilterTranslate p f.conjugate) :=
    .of_observable _ (T.ultrafilterTranslate_mem_generatedProductsClosure U hp f.conjugate)
  have hconj := hoc.ae_eq o.conjugate (T.ultrafilterTranslate_conjugate_ae p f)
  have h := (HasGeneratedRepresentative.const (T := T) (U := U) (2 : ℂ)⁻¹).mul (ho.add hconj)
  simpa only [o, BoundedObservable.conjugate_apply, mul_comm (2 : ℂ)⁻¹, ← div_eq_mul_inv,
    ← Complex.re_eq_add_conj] using h

theorem hasGeneratedRepresentative_ultrafilterTranslate_im (T : System G X)
    (U : Set (Ultrafilter G)) {p : Ultrafilter G} (hp : p ∈ U) (f : BoundedObservable X) :
    HasGeneratedRepresentative T U (fun x => ((T.ultrafilterTranslate p f x).im : ℂ)) := by
  let o := T.ultrafilterTranslate p f
  have ho : HasGeneratedRepresentative T U o :=
    .of_observable o (T.ultrafilterTranslate_mem_generatedProductsClosure U hp f)
  have hoc : HasGeneratedRepresentative T U (T.ultrafilterTranslate p f.conjugate) :=
    .of_observable _ (T.ultrafilterTranslate_mem_generatedProductsClosure U hp f.conjugate)
  have hconj := hoc.ae_eq o.conjugate (T.ultrafilterTranslate_conjugate_ae p f)
  have h := (ho.sub hconj).mul (HasGeneratedRepresentative.const (T := T) (U := U)
    ((2 : ℂ) * Complex.I)⁻¹)
  simpa only [o, BoundedObservable.conjugate_apply, ← div_eq_mul_inv,
    ← Complex.im_eq_sub_conj] using h

end System

end Mixing
end

/-! ## Mixing.GeneratedDensity -/

/-! # Density from measurable generation -/

section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace Mixing

variable {G X : Type*} [CommGroup G] [m : MeasurableSpace X]

namespace System

private theorem hasGeneratedRepresentative_bounded_map_of_image (T : System G X)
    (U : Set (Ultrafilter G)) {p : Ultrafilter G} (f : Lp ℂ 2 T.measure)
    (r : ℂ → ℝ) (hr : Continuous r) (hrBound : ∀ z, |r z| ≤ ‖z‖)
    (hR : ∀ b : BoundedObservable X,
      HasGeneratedRepresentative T U (fun x => (r (T.ultrafilterTranslate p b x) : ℂ)))
    (ψ : ℝ → ℝ) (hψ : Continuous ψ) {C : ℝ} (hC₀ : 0 ≤ C) (hC : ∀ t, |ψ t| ≤ C) :
    HasGeneratedRepresentative T U
      (fun x => (ψ (r (ultrafilterOperator T.koopmanRep p f x)) : ℂ)) := by
  let Q := ultrafilterOperator T.koopmanRep p
  obtain ⟨u, hu, hULim⟩ := mem_closure_iff_seq_limit.mp
    (BoundedObservable.denseRange_l2 T.measure f)
  choose b hb using hu
  have hBLim : Tendsto (fun n => (b n).l2 T.measure) atTop (𝓝 f) := by
    simpa only [hb] using hULim
  have hQLim : Tendsto (fun n => Q ((b n).l2 T.measure)) atTop (𝓝 (Q f)) :=
    (Q.continuous.tendsto f).comp hBLim
  obtain ⟨φ, _, hφ⟩ := (tendstoInMeasure_of_tendsto_Lp hQLim).exists_seq_tendsto_ae
  let v (n : ℕ) := T.ultrafilterTranslate p (b (φ n))
  have hReps : ∀ᵐ x ∂T.measure, ∀ n, v n x = Q ((b (φ n)).l2 T.measure) x :=
    ae_all_iff.mpr fun n => T.ultrafilterTranslate_ae p (b (φ n))
  let w : BoundedObservable X :=
    ⟨fun x => ψ (r (Q f x)), Complex.continuous_ofReal.measurable.comp
      (hψ.measurable.comp (hr.measurable.comp (Lp.stronglyMeasurable (Q f)).measurable)),
      C, hC₀, fun x => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hC (r (Q f x))⟩
  have hV (n : ℕ) :
      HasGeneratedRepresentative T U (fun x => (ψ (r (v n x)) : ℂ)) :=
    (hR (b (φ n))).continuous_real (hr.measurable.comp (v n).measurable)
      (fun x => (hrBound _).trans ((v n).norm_le x)) ψ hψ hC₀ hC
  have hLim : ∀ᵐ x ∂T.measure,
      Tendsto (fun n => (ψ (r (v n x)) : ℂ)) atTop (𝓝 (w x)) := by
    filter_upwards [hφ, hReps] with x hx hRep
    simp only [hRep]
    exact (Complex.continuous_ofReal.tendsto _).comp ((hψ.tendsto _).comp ((hr.tendsto _).comp hx))
  exact HasGeneratedRepresentative.of_ae_tendsto w hV
    (fun n x => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hC (r (v n x))) hLim

private def ramp (a : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  max 0 (min 1 ((n : ℝ) * (a - t)))

private theorem continuous_ramp (a : ℝ) (n : ℕ) : Continuous (ramp a n) :=
  continuous_const.max (continuous_const.min (continuous_const.mul (continuous_const.sub continuous_id)))

private theorem abs_ramp_le (a : ℝ) (n : ℕ) (t : ℝ) : |ramp a n t| ≤ 1 := by
  rw [abs_of_nonneg (le_max_left _ _)]
  exact max_le zero_le_one (min_le_left _ _)

private theorem tendsto_ramp (a t : ℝ) :
    Tendsto (fun n => ((ramp a n t : ℝ) : ℂ)) atTop
      (𝓝 ((Iio a).indicator (fun _ => (1 : ℂ)) t)) := by
  classical
  by_cases ht : t < a
  · have hPos : 0 < a - t := sub_pos.mpr ht
    have hEv : ∀ᶠ n : ℕ in atTop, 1 ≤ (n : ℝ) * (a - t) :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
        (eventually_ge_atTop (1 / (a - t))) |>.mono
          fun n hn => (div_le_iff₀ hPos).mp hn
    apply tendsto_const_nhds.congr'
    filter_upwards [hEv] with n hn
    simp [ramp, ht, min_eq_left hn]
  · have hNonpos : a - t ≤ 0 := sub_nonpos.mpr (le_of_not_gt ht)
    apply tendsto_const_nhds.congr'
    exact Eventually.of_forall fun n => by
      have hMul : (n : ℝ) * (a - t) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hNonpos
      simp [ramp, ht, min_eq_right (hMul.trans zero_le_one), max_eq_left hMul]

private noncomputable def indicatorObs (s : Set X) (hs : MeasurableSet s) : BoundedObservable X where
  toFun := s.indicator (fun _ => 1)
  measurable := measurable_const.indicator hs
  bound := 1
  bound_nonneg := zero_le_one
  norm_le x := by
    classical
    by_cases h : x ∈ s <;> simp [h]

private theorem hasGeneratedRepresentative_threshold (T : System G X)
    (U : Set (Ultrafilter G)) {p : Ultrafilter G} (f : Lp ℂ 2 T.measure)
    (r : ℂ → ℝ) (hr : Continuous r) (hrBound : ∀ z, |r z| ≤ ‖z‖)
    (hR : ∀ b : BoundedObservable X,
      HasGeneratedRepresentative T U (fun x => (r (T.ultrafilterTranslate p b x) : ℂ)))
    (a : ℝ) : HasGeneratedRepresentative T U
      ((fun x => r (ultrafilterOperator T.koopmanRep p f x)) ⁻¹' Iio a |>.indicator (fun _ => 1)) := by
  let v (x : X) := r (ultrafilterOperator T.koopmanRep p f x)
  let s := v ⁻¹' Iio a
  have hs : MeasurableSet s :=
    (hr.measurable.comp (Lp.stronglyMeasurable _).measurable) measurableSet_Iio
  let w := indicatorObs s hs
  have hRamp (n : ℕ) : HasGeneratedRepresentative T U (fun x => (ramp a n (v x) : ℂ)) :=
    T.hasGeneratedRepresentative_bounded_map_of_image U f r hr hrBound hR
      (ramp a n) (continuous_ramp a n) zero_le_one (abs_ramp_le a n)
  exact HasGeneratedRepresentative.of_ae_tendsto w hRamp
    (fun n x => by simpa only [Complex.norm_real, Real.norm_eq_abs] using abs_ramp_le a n (v x))
    (Eventually.of_forall fun x => tendsto_ramp a (v x))

private def prefixUnion (s : ℕ → Set X) : ℕ → Set X
  | 0 => ∅
  | n + 1 => prefixUnion s n ∪ s n

omit m in
private theorem prefixUnion_mono (s : ℕ → Set X) : Monotone (prefixUnion s) :=
  monotone_nat_of_le_succ (fun _ => subset_union_left)

omit m in
private theorem prefixUnion_subset_iUnion (s : ℕ → Set X) (n : ℕ) :
    prefixUnion s n ⊆ ⋃ i, s i := by
  induction n with
  | zero => exact empty_subset _
  | succ n ih => exact union_subset ih (subset_iUnion s n)

omit m in
private theorem tendsto_indicator_prefixUnion (s : ℕ → Set X) (x : X) :
    Tendsto (fun n => (prefixUnion s n).indicator (fun _ => (1 : ℂ)) x) atTop
      (𝓝 ((⋃ i, s i).indicator (fun _ => 1) x)) := by
  classical
  apply tendsto_const_nhds.congr'
  by_cases h : x ∈ ⋃ i, s i
  · obtain ⟨i, hi⟩ := mem_iUnion.mp h
    filter_upwards [eventually_ge_atTop (i + 1)] with n hn
    have hmem : x ∈ prefixUnion s n :=
      prefixUnion_mono s hn (mem_union_right _ hi)
    simp [h, hmem]
  · exact Eventually.of_forall fun n => by
      have hn : x ∉ prefixUnion s n := fun hx => h (prefixUnion_subset_iUnion s n hx)
      simp [h, hn]

private theorem generated_indicator_compl (T : System G X) (U : Set (Ultrafilter G))
    {s : Set X} (h : HasGeneratedRepresentative T U (s.indicator (fun _ => 1))) :
    HasGeneratedRepresentative T U (sᶜ.indicator (fun _ => 1)) := by
  classical
  convert (HasGeneratedRepresentative.const 1).sub h using 1
  funext x
  by_cases hx : x ∈ s <;> simp [hx]

private theorem generated_indicator_union (T : System G X) (U : Set (Ultrafilter G))
    {s t : Set X} (hs : HasGeneratedRepresentative T U (s.indicator (fun _ => 1)))
    (ht : HasGeneratedRepresentative T U (t.indicator (fun _ => 1))) :
    HasGeneratedRepresentative T U ((s ∪ t).indicator (fun _ => 1)) := by
  classical
  have hS := T.generated_indicator_compl U hs
  have hT := T.generated_indicator_compl U ht
  convert (HasGeneratedRepresentative.const 1).sub (hS.mul hT) using 1
  funext x
  by_cases hx : x ∈ s <;> by_cases hy : x ∈ t <;> simp [hx, hy]

/-- The σ-algebra whose measurable sets have indicators in the product span closure. -/
@[instance_reducible]
private def productSigma (T : System G X) (U : Set (Ultrafilter G)) : MeasurableSpace X where
  MeasurableSet' s := MeasurableSet s ∧ HasGeneratedRepresentative T U (s.indicator (fun _ => 1))
  measurableSet_empty := ⟨MeasurableSet.empty, by simpa using
    (HasGeneratedRepresentative.const (T := T) (U := U) 0)⟩
  measurableSet_compl s hs := ⟨hs.1.compl, T.generated_indicator_compl U hs.2⟩
  measurableSet_iUnion s hs := by
    let w := indicatorObs (⋃ n, s n) (MeasurableSet.iUnion fun i => (hs i).1)
    refine ⟨MeasurableSet.iUnion fun i => (hs i).1, ?_⟩
    have hPrefix (n : ℕ) :
        HasGeneratedRepresentative T U ((prefixUnion s n).indicator (fun _ => 1)) := by
      induction n with
      | zero => simpa [prefixUnion] using (HasGeneratedRepresentative.const (T := T) (U := U) 0)
      | succ n ih => exact T.generated_indicator_union U ih (hs n).2
    refine HasGeneratedRepresentative.of_ae_tendsto w hPrefix (C := 1) ?_
      (Eventually.of_forall fun x => tendsto_indicator_prefixUnion s x)
    intro n x
    classical
    by_cases h : x ∈ prefixUnion s n <;> simp [h]

private theorem generatedSigma_le_productSigma (T : System G X) (U : Set (Ultrafilter G)) :
    T.generatedSigma U ≤ T.productSigma U := by
  apply MeasurableSpace.generateFrom_le
  rintro s (⟨hs, hμs⟩ | ⟨p, hp, f, B, hB, rfl⟩)
  · refine ⟨hs, ?_⟩
    apply (HasGeneratedRepresentative.const (T := T) (U := U) 0).ae_eq (indicatorObs s hs)
    have hAE : ∀ᵐ x ∂T.measure, x ∉ s := by
      simpa only [ae_iff, Classical.not_not, Set.ofPred_mem_eq] using hμs
    filter_upwards [hAE] with x hx
    simp [indicatorObs, hx]
  · let v := ultrafilterOperator T.koopmanRep p f
    have hSource : Measurable (v : X → ℂ) := (Lp.stronglyMeasurable v).measurable
    have hRe : @Measurable X ℝ (T.productSigma U) _ (fun x => (v x).re) := by
      apply measurable_of_Iio
      intro a
      exact ⟨(Complex.continuous_re.measurable.comp hSource) measurableSet_Iio,
        T.hasGeneratedRepresentative_threshold U f Complex.re Complex.continuous_re
          Complex.abs_re_le_norm (fun b => T.hasGeneratedRepresentative_ultrafilterTranslate_re U hp b) a⟩
    have hIm : @Measurable X ℝ (T.productSigma U) _ (fun x => (v x).im) := by
      apply measurable_of_Iio
      intro a
      exact ⟨(Complex.continuous_im.measurable.comp hSource) measurableSet_Iio,
        T.hasGeneratedRepresentative_threshold U f Complex.im Complex.continuous_im
          Complex.abs_im_le_norm (fun b => T.hasGeneratedRepresentative_ultrafilterTranslate_im U hp b) a⟩
    have hMeas : @Measurable X ℂ (T.productSigma U) _ v := by
      have he : (fun x => ((v x).re : ℂ) + ((v x).im : ℂ) * Complex.I) = (v : X → ℂ) :=
        funext fun x => Complex.re_add_im (v x)
      rw [← he]
      exact (Complex.continuous_ofReal.measurable.comp hRe).add
        ((Complex.continuous_ofReal.measurable.comp hIm).mul measurable_const)
    exact hMeas hB

/-- Full σ-algebra generation implies L² density of the linear span of the products
of bounded Koopman ultrafilter translates. -/
theorem isUGenerated_of_generatedSigma_eq (T : System G X) (U : Set (Ultrafilter G))
    (hGen : T.generatedSigma U = m) : T.IsUGenerated U := by
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  change T.generatedProductsClosure U = ⊤
  apply top_unique
  intro v _
  refine Lp.induction (μ := T.measure) (p := 2) (by norm_num)
    (fun v => v ∈ T.generatedProductsClosure U) ?_ ?_ ?_ v
  · intro c s hs hμs
    have hSet := T.generatedSigma_le_productSigma U s (hGen.symm ▸ hs)
    obtain ⟨b, hb, hB⟩ := hSet.2
    let v := Lp.simpleFunc.indicatorConst (E := ℂ) (μ := T.measure) 2 hs hμs.ne c
    have hv := (Lp.simpleFunc.toSimpleFunc_eq_toFun v).symm.trans
      (Lp.simpleFunc.toSimpleFunc_indicatorConst hs hμs.ne c)
    have he : (v : Lp ℂ 2 T.measure) = ((BoundedObservable.const c).mul b).l2 T.measure := by
      apply Lp.ext
      filter_upwards [hv, ((BoundedObservable.const c).mul b).coe_l2 T.measure] with x hx hy
      rw [hx, hy, BoundedObservable.mul_apply, BoundedObservable.const_apply, congrFun hb x]
      classical
      by_cases h : x ∈ s <;> simp [h]
    change (v : Lp ℂ 2 T.measure) ∈ T.generatedProductsClosure U
    rw [he, BoundedObservable.l2_const_mul]
    exact (T.generatedProductsClosure U).smul_mem c hB
  · intro f g hf hg _ hF hG
    exact (T.generatedProductsClosure U).add_mem hF hG
  · exact T.isClosed_generatedProductsClosure U

end System

end Mixing
end

/-! ## Mixing.IdentityDisjointness -/

section

noncomputable section

namespace Mixing

open MeasureTheory Set Filter
open scoped ENNReal

variable {G X Y : Type*} [Group G] [MeasurableSpace X] [MeasurableSpace Y]

/-- A system with the identity action at every group element. -/
def System.identity (G : Type*) [Group G] (ν : Measure Y) [IsProbabilityMeasure ν] :
    System G Y where
  measure := ν
  probability := inferInstance
  act _ := id
  act_one := rfl
  act_mul _ _ := rfl
  preserves _ := MeasurePreserving.id ν

/-- A system with an ergodic acting element is disjoint from every identity system. -/
theorem disjoint_identity_of_ergodic (S : System G X) (g : G)
    (he : Ergodic (S.act g) S.measure) (ν : Measure Y) [IsProbabilityMeasure ν] :
    Disjoint S (System.identity G ν) := by
  intro joining hj
  have : IsProbabilityMeasure joining := hj.probability
  symm
  apply Measure.prod_eq
  intro A B hA hB
  let η := joining.restrict (Prod.snd ⁻¹' B)
  let τ := η.map Prod.fst
  have hτ : τ ≤ S.measure := by
    rw [← hj.fst.map_eq]
    exact Measure.map_mono Measure.restrict_le_self (by fun_prop)
  have hfin : IsFiniteMeasure τ := ⟨(hτ univ).trans_lt (measure_lt_top _ _)⟩
  have hpres : MeasurePreserving (S.prodAct (System.identity G ν) g) η η := by
    apply (hj.invariant g).restrict_preimage (measurable_snd hB)
  have hτpres : MeasurePreserving (S.act g) τ τ := by
    refine ⟨(S.preserves g).measurable, ?_⟩
    have hcomp : S.act g ∘ Prod.fst = Prod.fst ∘ S.prodAct (System.identity G ν) g := rfl
    change (η.map Prod.fst).map (S.act g) = η.map Prod.fst
    rw [Measure.map_map (S.preserves g).measurable measurable_fst, hcomp,
      ← Measure.map_map measurable_fst hpres.measurable, hpres.map_eq]
  obtain ⟨c, hc⟩ := he.eq_smul_of_absolutelyContinuous hτpres hτ.absolutelyContinuous
  have hrect : τ A = joining (A ×ˢ B) := by
    change (joining.restrict (Prod.snd ⁻¹' B)).map Prod.fst A = _
    rw [Measure.map_apply measurable_fst hA, Measure.restrict_apply (measurable_fst hA)]
    rfl
  have huniv : τ univ = ν B := by
    change (joining.restrict (Prod.snd ⁻¹' B)).map Prod.fst univ = _
    rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ]
    exact hj.snd.measure_preimage hB.nullMeasurableSet
  have hc_eq : c = ν B := by
    rw [hc, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one] at huniv
    exact huniv
  rw [← hrect, hc, hc_eq, Measure.smul_apply, smul_eq_mul, mul_comm]
  rfl

/-- A factor with an event of intermediate measure produces a non-product graph joining. -/
theorem FactorMap.not_disjoint_of_event {S : System G X} {T : System G Y}
    (f : FactorMap S T) {B : Set Y} (hB : MeasurableSet B) (hB₀ : 0 < T.measure B)
    (hB₁ : T.measure B < 1) : ¬ Disjoint S T := by
  intro hd
  let π : X → X × Y := fun x ↦ (x, f.toFun x)
  have hπ : Measurable π := measurable_id.prodMk f.preserves.measurable
  let A := f.toFun ⁻¹' B
  have hA : MeasurableSet A := f.preserves.measurable hB
  have h := hd _ f.graph_isJoining
  change S.measure.map π = S.measure.prod T.measure at h
  have hp : π ⁻¹' (A ×ˢ B) = A := by
    ext x
    change (x ∈ A ∧ x ∈ A) ↔ x ∈ A
    exact and_self_iff
  have hmass := congrArg (fun m : Measure (X × Y) ↦ m (A ×ˢ B)) h
  change S.measure.map π (A ×ˢ B) = S.measure.prod T.measure (A ×ˢ B) at hmass
  rw [Measure.map_apply hπ (hA.prod hB), hp, Measure.prod_prod] at hmass
  change S.measure (f.toFun ⁻¹' B) = S.measure (f.toFun ⁻¹' B) * T.measure B at hmass
  rw [f.preserves.measure_preimage hB.nullMeasurableSet] at hmass
  have htop : T.measure B ≠ ∞ :=
    (measure_lt_top T.measure _).ne
  have hlt : T.measure B * T.measure B < 1 * T.measure B :=
    ENNReal.mul_lt_mul_left hB₀.ne' htop hB₁
  rw [one_mul, ← hmass] at hlt
  exact (lt_irrefl _ hlt)

/-- Theorem 1.1(i), for an action of a group generated by one element.

The specialization to the paper's transformation takes the generator to be `1 : ℤ`
in multiplicative notation. -/
theorem theorem1_1_i (S : System G X) (g₀ : G) (hgen : ∀ g : G, ∃ n : ℤ, g = g₀ ^ n) :
    Ergodic (S.act g₀) S.measure ↔
      ∀ (Y : Type) [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν],
        Disjoint S (System.identity G ν) := by
  constructor
  · intro h Y _ ν _
    exact disjoint_identity_of_ergodic S g₀ h ν
  · intro hd
    apply Ergodic.of_preimage_eq (S.preserves g₀)
    intro A hA hAg
    by_contra h
    have hm₀ : 0 < S.measure A := by
      refine pos_iff_ne_zero.mpr fun hz ↦ h ?_
      exact eventuallyEmptyOrUniv_iff.mpr (Or.inr (by simpa [ae_iff] using hz))
    have hm₁ : S.measure A < 1 := by
      refine lt_of_le_of_ne (prob_le_one) fun he ↦ h ?_
      have hz : S.measure Aᶜ = 0 := by rw [prob_compl_eq_one_sub hA, he, tsub_self]
      exact eventuallyEmptyOrUniv_iff.mpr (Or.inl (by
        rw [ae_iff]
        exact hz))
    let K : Subgroup G :=
      { carrier := {g | S.act g ⁻¹' A = A}
        one_mem' := by change S.act 1 ⁻¹' A = A; rw [S.act_one, preimage_id]
        mul_mem' := fun {g k} hg hk ↦ by
          change S.act g ⁻¹' A = A at hg
          change S.act k ⁻¹' A = A at hk
          change S.act (g * k) ⁻¹' A = A
          rw [S.act_mul]
          change S.act k ⁻¹' (S.act g ⁻¹' A) = A
          rw [hg, hk]
        inv_mem' := fun {g} hg ↦ by
          change S.act g ⁻¹' A = A at hg
          change S.act g⁻¹ ⁻¹' A = A
          calc
            S.act g⁻¹ ⁻¹' A = S.act g⁻¹ ⁻¹' (S.act g ⁻¹' A) :=
              congrArg (fun B ↦ S.act g⁻¹ ⁻¹' B) hg.symm
            _ = A := by
              change (S.act g ∘ S.act g⁻¹) ⁻¹' A = A
              rw [← S.act_mul, mul_inv_cancel, S.act_one, preimage_id] }
    have hAact (g : G) : S.act g ⁻¹' A = A := by
      obtain ⟨n, rfl⟩ := hgen g
      exact K.zpow_mem hAg n
    classical
    let t : X → Bool := fun x ↦ if x ∈ A then true else false
    have ht : Measurable t := measurable_const.ite hA measurable_const
    let ν := S.measure.map t
    have hν : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff ht.aemeasurable).2
      inferInstance
    let T := System.identity G ν
    let f : FactorMap S T :=
      ⟨t, ⟨ht, rfl⟩, fun g ↦ by
        funext x
        have he : S.act g x ∈ A ↔ x ∈ A :=
          congrArg (fun E : Set X ↦ x ∈ E) (hAact g) |>.to_iff
        change t (S.act g x) = t x
        simp [t, he]⟩
    have hpre : t ⁻¹' ({true} : Set Bool) = A := by ext x; simp [t]
    have hm : T.measure ({true} : Set Bool) = S.measure A := by
      change S.measure.map t {true} = _
      rw [Measure.map_apply ht (measurableSet_singleton true), hpre]
    exact f.not_disjoint_of_event (measurableSet_singleton true) (by rwa [hm]) (by rwa [hm])
      (hd Bool ν)

end Mixing
end
end

/-! ## Mixing.GeneratedDisjointness -/

section

namespace Mixing

open Filter MeasureTheory Set

universe u

variable {G : Type*} {X : Type u} [CommGroup G] [MeasurableSpace X]

/-- Failure of U-mixing gives a nontrivial event in the generated factor. -/
theorem System.generatedFactor_nontrivial_of_not_isUMixing
    {S : System G X} {P : Set (Ultrafilter G)} (hmix : ¬ S.IsUMixing P) :
    ∃ B : Set (WithSigma (S.generatedSigma P)), MeasurableSet B ∧
      0 < (S.generatedFactor P).measure B ∧ (S.generatedFactor P).measure B < 1 := by
  let T := S.generatedFactor P
  let F := S.generatedFactorMap P
  change ¬ ∀ p ∈ P, ultrafilterOperator S.koopmanZeroRep p = 0 at hmix
  push Not at hmix
  obtain ⟨p, hp, hnz⟩ := hmix
  have hvec : ∃ f, ultrafilterOperator S.koopmanZeroRep p f ≠ 0 := by
    by_contra! h
    apply hnz
    exact ContinuousLinearMap.ext fun f ↦ (h f).trans (zero_apply f).symm
  obtain ⟨f, hf⟩ := hvec
  let v := ultrafilterOperator S.koopmanZeroRep p f
  have hsub : Intertwines S.koopmanZeroRep S.koopmanRep (meanZero S.measure).subtypeL :=
    fun _ _ ↦ rfl
  have hv : (v : Lp ℂ 2 S.measure) = ultrafilterOperator S.koopmanRep p f :=
    hsub.ultrafilter p f
  obtain ⟨w, hw⟩ := S.range_ultrafilterOperator_le_generatedFactor_pullback P hp ⟨f, hv.symm⟩
  by_contra h
  have hpre : PreErgodic id T.measure := by
    apply PreErgodic.of_preimage_eq
      (MeasurePreserving.id T.measure).quasiMeasurePreserving
    intro B hB _
    rw [eventuallyEmptyOrUniv_iff, ae_iff, ae_iff]
    rcases eq_or_ne (T.measure B) 0 with hz | hz
    · exact Or.inr (by simpa only [not_not, ofPred_mem_eq] using hz)
    · left
      have hle : T.measure B ≤ 1 := prob_le_one
      have hge : 1 ≤ T.measure B := not_lt.mp fun hlt ↦ h ⟨B, hB, pos_iff_ne_zero.mpr hz, hlt⟩
      have he := hle.antisymm hge
      change T.measure Bᶜ = 0
      rw [prob_compl_eq_one_sub hB, he, tsub_self]
  obtain ⟨c, hc⟩ := hpre.ae_eq_const_of_ae_eq_comp (Lp.stronglyMeasurable w).measurable rfl
  have hc' : (v : Lp ℂ 2 S.measure) =ᵐ[S.measure] Function.const X c := by
    rw [← hw]
    exact (Lp.coeFn_compMeasurePreserving w F.preserves).trans
      (F.preserves.quasiMeasurePreserving.ae_eq_comp hc)
  have hcv := (mem_meanZero_iff_integral S.measure (v : Lp ℂ 2 S.measure)).mp v.property
  rw [integral_congr_ae hc'] at hcv
  change (∫ _ : X, c ∂S.measure) = 0 at hcv
  simp [integral_const, measureReal_def] at hcv
  apply hf
  apply Subtype.ext
  apply Lp.ext
  simp only [hcv] at hc'
  exact hc'.trans (Lp.coeFn_zero (E := ℂ) (p := 2) (μ := S.measure)).symm

/-- The implication of Theorem 1.3 from disjointness to mixing, once the generated
factor is expressed in the finite-product density formulation. -/
theorem theorem1_3_ii_iii_of_generatedFactor (S : System G X) (P : Set (Ultrafilter G))
    (hgen : (S.generatedFactor P).IsUGenerated P)
    (hd : ∀ (Y : Type u) [MeasurableSpace Y] (T : System G Y), T.IsUGenerated P → Disjoint S T) :
    S.IsUMixing P := by
  by_contra hmix
  obtain ⟨B, hB, h₀, h₁⟩ := S.generatedFactor_nontrivial_of_not_isUMixing hmix
  exact (S.generatedFactorMap P).not_disjoint_of_event hB h₀ h₁
    (hd _ (S.generatedFactor P) hgen)

/-- The nontriviality assertion of Corollary 1. A nontrivial factor of a generated
system has a nontrivial generated factor of its own. -/
theorem corollary1_nontrivial {Y : Type*} [MeasurableSpace Y]
    {S : System G X} {T : System G Y} {P : Set (Ultrafilter G)}
    (hgen : S.IsUGenerated P) (f : FactorMap S T)
    {B : Set Y} (hB : MeasurableSet B) (hB₀ : 0 < T.measure B) (hB₁ : T.measure B < 1) :
    ∃ A : Set (WithSigma (T.generatedSigma P)), MeasurableSet A ∧
      0 < (T.generatedFactor P).measure A ∧ (T.generatedFactor P).measure A < 1 := by
  apply T.generatedFactor_nontrivial_of_not_isUMixing
  intro hmix
  exact f.not_disjoint_of_event hB hB₀ hB₁
    (System.disjoint_of_isUGenerated hgen hmix)

end Mixing
end

/-! ## Mixing.GenerationAgreement -/

section

namespace Mixing

open Filter MeasureTheory Set
open scoped BigOperators

variable {G X : Type*} [CommGroup G] [m : MeasurableSpace X]

/-- The finite-product density definition implies generation of the full σ-algebra. -/
theorem System.generatedSigma_eq_of_isUGenerated {S : System G X} {P : Set (Ultrafilter G)}
    (hgen : S.IsUGenerated P) : S.generatedSigma P = m := by
  let F := S.generatedFactorMap P
  let J := F.pullback.toLinearMap
  have hmem {p : Ultrafilter G} (hp : p ∈ P) (f : BoundedObservable X) :
      @Measurable X ℂ (S.generatedSigma P) _ (S.ultrafilterTranslate p f) :=
    S.generatedSigma_measurable_of_ae_eq P (S.ultrafilterTranslate p f).measurable
      (S.generatedSigma_measurable_image P hp (f.l2 S.measure))
      (S.ultrafilterTranslate_ae p f)
  have hprod : S.generatedProducts P ⊆ (J.range : Set (Lp ℂ 2 S.measure)) := by
    rintro _ ⟨n, p, f, hp, rfl⟩
    have hMeas : @Measurable X ℂ (S.generatedSigma P) _
        (S.ultrafilterProduct p f : X → ℂ) := by
      let _ : MeasurableSpace X := S.generatedSigma P
      exact Finset.measurable_prod Finset.univ (fun i _ ↦ hmem (hp i) (f i))
    exact S.mem_range_generatedFactor_pullback
      (S.generatedSigma_measurable_of_ae_eq P (Lp.stronglyMeasurable _).measurable hMeas
        ((S.ultrafilterProduct p f).coe_l2 S.measure))
  have hRangeClosed : IsClosed (J.range : Set (Lp ℂ 2 S.measure)) :=
    F.pullback.isometry.isClosedEmbedding.isClosed_range
  have hcl := closure_minimal (show _ ⊆ (J.range : Set (Lp ℂ 2 S.measure)) from
    Submodule.span_le.mpr hprod) hRangeClosed
  change Dense (Submodule.span ℂ (S.generatedProducts P) : Set (Lp ℂ 2 S.measure)) at hgen
  rw [hgen.closure_eq] at hcl
  apply le_antisymm (S.generatedSigma_le P)
  intro B hB
  let e := indicatorConstLp 2 hB (measure_ne_top S.measure B) (1 : ℂ)
  obtain ⟨w, hw⟩ := hcl (Set.mem_univ e)
  have hw' : F.pullback w = e := hw
  have hm : @Measurable X ℂ (S.generatedSigma P) _ w := (Lp.stronglyMeasurable w).measurable
  have h : (w : WithSigma (S.generatedSigma P) → ℂ) =ᵐ[S.measure]
      B.indicator (fun _ ↦ 1) := by
    have hPull := Lp.coeFn_compMeasurePreserving w F.preserves
    change F.pullback w =ᵐ[S.measure] w at hPull
    rw [hw'] at hPull
    exact hPull.symm.trans indicatorConstLp_coeFn
  have hind : @Measurable X ℂ (S.generatedSigma P) _ (B.indicator fun _ ↦ 1) :=
    S.generatedSigma_measurable_of_ae_eq P (measurable_const.indicator hB) hm h.symm
  have hpre : (B.indicator (fun _ ↦ (1 : ℂ))) ⁻¹' ({1} : Set ℂ) = B := by
    classical
    ext x
    by_cases hx : x ∈ B <;> simp [hx]
  rw [← hpre]
  exact hind (measurableSet_singleton _)

end Mixing
end

/-! ## Mixing.MainTheorems -/

section

namespace Mixing

open Set

universe u

variable {G : Type*} {X : Type u} [CommGroup G] [MeasurableSpace X]

/-- The two formulations of generation used in Sections 4 and 6. -/
theorem System.isUGenerated_iff_generatedSigma_eq (S : System G X) (P : Set (Ultrafilter G)) :
    S.IsUGenerated P ↔ S.generatedSigma P = ‹MeasurableSpace X› :=
  ⟨S.generatedSigma_eq_of_isUGenerated, S.isUGenerated_of_generatedSigma_eq P⟩

/-- Lemma 8. The generated factor is itself generated. -/
theorem lemma8 (S : System G X) (P : Set (Ultrafilter G)) :
    (S.generatedFactor P).IsUGenerated P :=
  (S.generatedFactor P).isUGenerated_of_generatedSigma_eq P (S.generatedSigma_idempotent P)

/-- Lemma 9. A joining is generated by the union of the ultrafilter families of
the joined systems. -/
theorem lemma9 {ι : Type*} {Y : ι → Type*} [∀ i, MeasurableSpace (Y i)]
    {S : ∀ i, System G (Y i)} {μ : MeasureTheory.Measure (∀ i, Y i)}
    (h : IsFamilyJoining S μ) (P : ι → Set (Ultrafilter G))
    (hgen : ∀ i, (S i).IsUGenerated (P i)) : h.system.IsUGenerated (⋃ i, P i) :=
  h.system.isUGenerated_of_generatedSigma_eq _
    (lemma9_generatedSigma h P (fun i ↦ (S i).generatedSigma_eq_of_isUGenerated (hgen i)))

/-- Theorem 1.3(ii) ⇔ (iii). -/
theorem theorem1_3_ii_iii (S : System G X) (P : Set (Ultrafilter G)) :
    (∀ (Y : Type u) [MeasurableSpace Y] (T : System G Y), T.IsUGenerated P → Disjoint S T) ↔
      S.IsUMixing P :=
  ⟨theorem1_3_ii_iii_of_generatedFactor S P (lemma8 S P),
    fun h _ _ T hT ↦ theorem1_3_iii_ii S P h T hT⟩

/-- Theorem 1.3. The two disjointness conditions are equivalent to U-mixing. -/
theorem theorem1_3 (S : System G X) (P : Set (Ultrafilter G)) :
    (S.IsUMixing P ↔
      ∀ (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        (V : G →* (K ≃ₗᵢ[ℂ] K)), IsUGenerated V P →
        SpectrallyDisjoint S.koopmanZeroRep V) ∧
    (S.IsUMixing P ↔
      ∀ (Y : Type u) [MeasurableSpace Y] (T : System G Y), T.IsUGenerated P → Disjoint S T) :=
  ⟨theorem1_3_i_iii S P, (theorem1_3_ii_iii S P).symm⟩

/-- Theorem 1.2. Here strongly mixing is expressed on the mean-zero Koopman
representation, and G-generated means generated by the free ultrafilters. -/
theorem theorem1_2 (S : System G X) :
    IsStronglyMixing S.koopmanZeroRep ↔
      ∀ (Y : Type u) [MeasurableSpace Y] (T : System G Y),
        T.IsUGenerated (freeUltrafilters G) → Disjoint S T :=
  (isStronglyMixing_iff_isUMixing_free S.koopmanZeroRep).trans
    (theorem1_3_ii_iii S (freeUltrafilters G)).symm

/-- Corollary 1, including generation and nontriviality of the factor obtained. -/
theorem corollary1 {Y : Type*} [MeasurableSpace Y]
    {S : System G X} {T : System G Y} {P : Set (Ultrafilter G)}
    (hgen : S.IsUGenerated P) (f : FactorMap S T)
    {B : Set Y} (hB : MeasurableSet B) (hB₀ : 0 < T.measure B) (hB₁ : T.measure B < 1) :
    (T.generatedFactor P).IsUGenerated P ∧
      ∃ A : Set (WithSigma (T.generatedSigma P)), MeasurableSet A ∧
        0 < (T.generatedFactor P).measure A ∧ (T.generatedFactor P).measure A < 1 :=
  ⟨lemma8 T P, corollary1_nontrivial hgen f hB hB₀ hB₁⟩

end Mixing
end

/-! ## Mixing.PartialRigidity -/

section

noncomputable section

namespace Mixing

open MeasureTheory Set
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The lower bound used in Proposition 7(i). -/
theorem norm_ge_of_partialRigidity {T M : H →L[ℂ] H} {a : ℝ}
    (ha : 0 ≤ a) (ha₁ : a ≤ 1) (hM : ‖M‖ ≤ 1)
    (hT : T = (a : ℂ) • 1 + ((1 - a : ℝ) : ℂ) • M) (f : H) :
    (2 * a - 1) * ‖f‖ ≤ ‖T f‖ := by
  have hf' : ‖M f‖ ≤ ‖f‖ :=
    (M.le_opNorm f).trans (by grw [hM, one_mul])
  have hnorm : ‖((1 - a : ℝ) : ℂ) • M f‖ ≤ (1 - a) * ‖f‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ha₁)]
    exact mul_le_mul_of_nonneg_left hf' (sub_nonneg.mpr ha₁)
  have htriangle := norm_sub_le (T f) (((1 - a : ℝ) : ℂ) • M f)
  have hsum : T f - ((1 - a : ℝ) : ℂ) • M f = (a : ℂ) • f := by
    rw [hT]
    simp
  rw [hsum, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha] at htriangle
  linarith [mul_add ‖f‖ a a, sub_mul 1 a ‖f‖]

/-- Proposition 7(i) at the Markov-operator step: only contractivity of the residual is needed. -/
theorem injective_of_partialRigidity {T M : H →L[ℂ] H} {a : ℝ}
    (ha : 1 / 2 < a) (ha₁ : a ≤ 1) (hM : ‖M‖ ≤ 1)
    (hT : T = (a : ℂ) • 1 + ((1 - a : ℝ) : ℂ) • M) :
    Function.Injective T := by
  intro f g hfg
  have h := norm_ge_of_partialRigidity (by linarith) ha₁ hM hT (f - g)
  have hTf : T (f - g) = 0 := by rw [map_sub, hfg, sub_self]
  by_contra hne
  rw [hTf, norm_zero] at h
  exact (not_le_of_gt (mul_pos (by linarith) (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))) h

/-- Proposition 7(ii) on the mean-zero space, where the constants projection vanishes. -/
theorem injective_of_partialWeakMixing {T : H →L[ℂ] H} {a : ℝ} (ha : a < 1)
    (hT : T = ((1 - a : ℝ) : ℂ) • 1) : Function.Injective T := by
  intro f g h
  rw [hT] at h
  have hne : ((1 - a : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sub_pos.mpr ha).ne'
  exact smul_right_injective _ hne h

section Atoms

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- A uniform lower bound on all neighbourhood balls transfers to the singleton. -/
theorem measure_singleton_ge_of_ball_lower_bound (μ : Measure X) [IsProbabilityMeasure μ]
    {a : ℝ≥0∞} {x : X} (hgap : ∀ r : ℝ, 0 < r → a ≤ μ (Metric.ball x r)) :
    a ≤ μ {x} := by
  let B (n : ℕ) := Metric.ball x (1 / ((n : ℝ) + 1))
  have hB : Antitone B := fun i j hij ↦
    Metric.ball_subset_ball (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hij))
  have hi : (⋂ n, B n) = {x} := by
    ext y
    simp only [mem_iInter, B, Metric.mem_ball, mem_singleton_iff]
    constructor
    · intro hy
      by_contra hne
      have hdist : 0 < dist y x := dist_pos.mpr hne
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / dist y x)
      have hd : 1 / ((n : ℝ) + 1) < dist y x := by
        apply (div_lt_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mpr
        have h₁ := (div_lt_iff₀ hdist).mp hn
        nlinarith
      exact (not_lt_of_ge hd.le) (hy n)
    · rintro rfl n
      simpa using (show 0 < 1 / ((n : ℝ) + 1) by positivity)
  rw [← hi, hB.measure_iInter (fun _ ↦ Metric.isOpen_ball.nullMeasurableSet)
    ⟨0, measure_ne_top _ _⟩]
  exact le_iInf fun n ↦ hgap _ (by positivity)

/-- The positive gap in fibre masses in Theorem 5.2 forces finite atomic support.

The bound on the cardinality is stated without rounding, as `card * a ≤ 1`. -/
theorem finite_support_of_support_ball_lower_bound [SecondCountableTopology X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    {a : ℝ≥0∞} (ha : 0 < a) (ha₁ : a ≤ 1)
    (hgap : ∀ x ∈ μ.support, ∀ r : ℝ, 0 < r → a ≤ μ (Metric.ball x r)) :
    ∃ s : Finset X, (s : Set X) = μ.support ∧ μ (s : Set X)ᶜ = 0 ∧
      (s.card : ℝ≥0∞) * a ≤ 1 := by
  classical
  have hfinset (s : Finset X) (hs : (s : Set X) ⊆ μ.support) : (s.card : ℝ≥0∞) * a ≤ 1 := by
    have hd : (↑s : Set X).PairwiseDisjoint (fun x ↦ ({x} : Set X)) :=
      fun _ _ _ _ hne ↦ disjoint_singleton.mpr hne
    calc
      (s.card : ℝ≥0∞) * a = ∑ _x ∈ s, a := by simp
      _ ≤ ∑ x ∈ s, μ {x} := Finset.sum_le_sum fun x hx ↦
        measure_singleton_ge_of_ball_lower_bound μ (hgap x (hs hx))
      _ = μ (⋃ x ∈ s, ({x} : Set X)) :=
        (measure_biUnion_finset hd fun x _ ↦ measurableSet_singleton x).symm
      _ ≤ 1 := prob_le_one
  have hs : μ.support.Finite := by
    by_contra hnot
    have hinf : μ.support.Infinite := hnot
    have hatop : a ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top ha₁
    have hareal : 0 < a.toReal := ENNReal.toReal_pos ha.ne' hatop
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / a.toReal)
    obtain ⟨s, hs, hcard⟩ := hinf.exists_subset_card_eq n
    have hbound := hfinset s hs
    have hreal := ENNReal.toReal_mono ENNReal.one_ne_top hbound
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_one, hcard] at hreal
    exact (not_lt_of_ge hreal) ((div_lt_iff₀ hareal).mp hn)
  exact ⟨hs.toFinset, hs.coe_toFinset, by rw [hs.coe_toFinset]; exact μ.measure_compl_support,
    hfinset _ (by rw [hs.coe_toFinset])⟩

/-- A probability measure with a positive gap in its nonzero measurable set
masses has finite support, with the cardinality bound of Theorem 5.2. -/
theorem finite_support_of_measure_gap [SecondCountableTopology X]
    (μ : Measure X) [IsProbabilityMeasure μ] {a : ℝ≥0∞} (ha : 0 < a) (ha₁ : a ≤ 1)
    (hgap : ∀ B, MeasurableSet B → μ B ≠ 0 → a ≤ μ B) :
    ∃ s : Finset X, (s : Set X) = μ.support ∧ μ (s : Set X)ᶜ = 0 ∧
      (s.card : ℝ≥0∞) * a ≤ 1 :=
  finite_support_of_support_ball_lower_bound μ ha ha₁ fun x hx r hr ↦
    hgap (Metric.ball x r) Metric.isOpen_ball.measurableSet
      ((Measure.mem_support_iff_forall x).mp hx _ (Metric.ball_mem_nhds _ hr)).ne'

end Atoms

end Mixing
end
end

/-! ## Mixing.InjectiveLimits -/

section

namespace Mixing

open MeasureTheory Set Filter
open scoped Topology

variable {G X : Type*} [CommGroup G] [MeasurableSpace X]

theorem System.ultrafilterOperator_constantOne (S : System G X) (p : Ultrafilter G) :
    ultrafilterOperator S.koopmanRep p (constantOne S.measure) = constantOne S.measure := by
  apply ext_inner_left ℂ
  intro f
  have hlim := tendsto_ultrafilterOperator_coeff S.koopmanRep p f (constantOne S.measure)
  have hEq : (fun g ↦ inner ℂ f (S.koopmanRep g (constantOne S.measure))) =
      fun _ ↦ inner ℂ f (constantOne S.measure) := by
    funext g
    exact congrArg (inner ℂ f) (S.koopman_constantOne g)
  rw [hEq] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

theorem System.injective_full_limit_of_injective_meanZero (S : System G X) (p : Ultrafilter G)
    (h : Function.Injective (ultrafilterOperator S.koopmanZeroRep p)) :
    Function.Injective (ultrafilterOperator S.koopmanRep p) := by
  let A := ultrafilterOperator S.koopmanRep p
  let A₀ := ultrafilterOperator S.koopmanZeroRep p
  have hsub : Intertwines S.koopmanZeroRep S.koopmanRep (meanZero S.measure).subtypeL :=
    fun _ _ ↦ rfl
  intro f k he
  let v := f - k
  have hv : A v = 0 := by simp [A, v, he]
  rw [← sub_eq_zero]
  change v = 0
  let v₀ := center S.measure v
  let c := inner ℂ (constantOne S.measure) v
  have hdecomp : v = (v₀ : Lp ℂ 2 S.measure) + c • constantOne S.measure :=
    eq_center_add S.measure v
  have hv₀ : A (v₀ : Lp ℂ 2 S.measure) = (A₀ v₀ : meanZero S.measure) :=
    (hsub.ultrafilter p v₀).symm
  rw [hdecomp, map_add, map_smul, S.ultrafilterOperator_constantOne p, hv₀] at hv
  have hzero : inner ℂ (constantOne S.measure) (A₀ v₀ : Lp ℂ 2 S.measure) = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (A₀ v₀).property
  have hc := congrArg (inner ℂ (constantOne S.measure)) hv
  rw [inner_add_right, hzero, zero_add, inner_smul_right, inner_constantOne_self,
    mul_one, inner_zero_right] at hc
  rw [hc, zero_smul, add_zero] at hv hdecomp
  have hv' : A₀ v₀ = 0 := Subtype.ext hv
  have hv₀' : v₀ = 0 := h (hv'.trans (map_zero A₀).symm)
  rw [hdecomp, hv₀']
  rfl

/-- The two final conclusions of Proposition 7 follow from injectivity on the
mean-zero space. This statement also applies to the polynomial case of Example 2. -/
theorem System.generated_and_spectrallyDisjoint_of_injective_limit
    (S : System G X) (p : Ultrafilter G)
    (h : Function.Injective (ultrafilterOperator S.koopmanZeroRep p)) :
    S.generatedSigma {p} = (inferInstance : MeasurableSpace X) ∧
      ∀ {Y : Type*} [MeasurableSpace Y] (T : System G Y), T.IsUMixing {p} →
        SpectrallyDisjoint S.koopmanZeroRep T.koopmanZeroRep := by
  constructor
  · apply System.generatedSigma_eq_of_isUGenerated
    apply System.isUGenerated_of_koopmanIsUGenerated
    apply (isUGenerated_iff _ _).2
    rw [Submodule.eq_bot_iff]
    intro f hf
    simp only [mixingSubspace, Submodule.mem_iInf, LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe] at hf
    have hf0 : ultrafilterOperator S.koopmanRep p f = 0 :=
      hf ⟨p, mem_singleton p⟩
    exact S.injective_full_limit_of_injective_meanZero p h (hf0.trans (map_zero _).symm)
  · intro Y _ T hT
    exact spectrallyDisjoint_of_ultrafilterOperator_injective S.koopmanZeroRep T.koopmanZeroRep
      p h (hT p (mem_singleton p))

end Mixing
end

/-! ## Mixing.JoiningSpectrum -/

section

noncomputable section

namespace Mixing

open MeasureTheory Set

variable {G X Y : Type*} [CommGroup G] [MeasurableSpace X] [MeasurableSpace Y]
variable {S : System G X} {T : System G Y} {joining : Measure (X × Y)}

theorem Intertwines.comp {H K L : Type*} [NormedAddCommGroup H] [NormedAddCommGroup K]
    [NormedAddCommGroup L] [InnerProductSpace ℂ H] [InnerProductSpace ℂ K]
    [InnerProductSpace ℂ L] {U : G →* (H ≃ₗᵢ[ℂ] H)} {V : G →* (K ≃ₗᵢ[ℂ] K)}
    {W : G →* (L ≃ₗᵢ[ℂ] L)} {J : H →L[ℂ] K} {K' : K →L[ℂ] L}
    (hK : Intertwines V W K') (hJ : Intertwines U V J) :
    Intertwines U W (K'.comp J) := by
  intro g x
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hJ g x, hK g (J x)]

/-- The centered correlation operator of a joining, realized by the two factor embeddings. -/
def IsJoining.crossOperator (h : IsJoining S T joining) :
    meanZero T.measure →L[ℂ] meanZero S.measure :=
  h.fstFactor.pullbackZero.adjoint.comp h.sndFactor.pullbackZero

theorem IsJoining.crossOperator_intertwines (h : IsJoining S T joining) :
    Intertwines T.koopmanZeroRep S.koopmanZeroRep h.crossOperator :=
  h.fstFactor.intertwines_pullbackZero.adjoint.comp h.sndFactor.intertwines_pullbackZero

theorem IsJoining.inner_pullbacks (h : IsJoining S T joining)
    (hz : h.crossOperator = 0) (f : Lp ℂ 2 S.measure) (k : Lp ℂ 2 T.measure) :
    inner ℂ (h.fstFactor.pullback f) (h.sndFactor.pullback k) =
      star (∫ x, f x ∂S.measure) * (∫ y, k y ∂T.measure) := by
  let f₀ := center S.measure f
  let k₀ := center T.measure k
  have hleft := h.fstFactor.pullback_mem_meanZero f₀
  have hright := h.sndFactor.pullback_mem_meanZero k₀
  rw [meanZero, Submodule.mem_orthogonal_singleton_iff_inner_left] at hleft
  rw [meanZero, Submodule.mem_orthogonal_singleton_iff_inner_right] at hright
  have hcross : inner ℂ (h.fstFactor.pullback f₀) (h.sndFactor.pullback k₀) = 0 := by
    change inner ℂ (h.fstFactor.pullbackZero f₀) (h.sndFactor.pullbackZero k₀) = 0
    rw [← ContinuousLinearMap.adjoint_inner_right]
    change inner ℂ f₀ (h.crossOperator k₀) = 0
    rw [hz, zero_apply, inner_zero_right]
  have hone : inner ℂ (h.fstFactor.pullback (constantOne S.measure))
      (h.sndFactor.pullback (constantOne T.measure)) = 1 := by
    rw [h.fstFactor.pullback_one, h.sndFactor.pullback_one]
    exact inner_constantOne_self h.system.measure
  have hleft' : inner ℂ (h.fstFactor.pullback f₀)
      (h.sndFactor.pullback (constantOne T.measure)) = 0 := by
    rw [h.sndFactor.pullback_one]
    exact hleft
  have hright' : inner ℂ (h.fstFactor.pullback (constantOne S.measure))
      (h.sndFactor.pullback k₀) = 0 := by
    rw [h.fstFactor.pullback_one]
    exact hright
  change inner ℂ (h.fstFactor.pullback f) (h.sndFactor.pullback k) = _
  have hf := eq_center_add S.measure f
  have hk := eq_center_add T.measure k
  change f = (f₀ : Lp ℂ 2 S.measure) + _ at hf
  change k = (k₀ : Lp ℂ 2 T.measure) + _ at hk
  conv_lhs => rw [hf, hk]
  simp only [map_add, map_smul, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, hcross, hleft', hright', hone,
    mul_zero, mul_one, zero_add, add_zero, inner_constantOne_left]
  exact mul_comm _ _

/-- A joining with zero centered correlation operator is the product joining. -/
theorem IsJoining.eq_prod_of_crossOperator_zero (h : IsJoining S T joining)
    (hz : h.crossOperator = 0) : joining = S.measure.prod T.measure := by
  have : IsProbabilityMeasure joining := h.probability
  symm
  apply Measure.prod_eq
  intro A B hA hB
  let f : Lp ℂ 2 S.measure := indicatorConstLp 2 hA (measure_ne_top _ _) 1
  let k : Lp ℂ 2 T.measure := indicatorConstLp 2 hB (measure_ne_top _ _) 1
  have hf : ∫ x, f x ∂S.measure = (S.measure.real A : ℂ) := by
    rw [integral_congr_ae indicatorConstLp_coeFn, integral_indicator hA, setIntegral_const]
    simp
  have hk : ∫ y, k y ∂T.measure = (T.measure.real B : ℂ) := by
    rw [integral_congr_ae indicatorConstLp_coeFn, integral_indicator hB, setIntegral_const]
    simp
  have hinner := h.inner_pullbacks hz f k
  rw [hf, hk, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul] at hinner
  change inner ℂ (Lp.compMeasurePreserving Prod.fst h.fst f)
    (Lp.compMeasurePreserving Prod.snd h.snd k) = _ at hinner
  unfold f k at hinner
  rw [Lp.indicatorConstLp_compMeasurePreserving, Lp.indicatorConstLp_compMeasurePreserving,
    L2.inner_indicatorConstLp_one_indicatorConstLp_one] at hinner
  have hset : Prod.fst ⁻¹' A ∩ Prod.snd ⁻¹' B = A ×ˢ B := rfl
  rw [hset] at hinner
  have hreal : (joining (A ×ˢ B)).toReal = (S.measure A * T.measure B).toReal := by
    rw [ENNReal.toReal_mul]
    exact Complex.ofReal_injective hinner
  have heq := congrArg ENNReal.ofReal hreal
  rwa [ENNReal.ofReal_toReal (measure_ne_top _ _),
    ENNReal.ofReal_toReal (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))] at heq

/-- The implication from spectral disjointness to Furstenberg disjointness in Section 2.3. -/
theorem disjoint_of_spectrallyDisjoint (hd : SpectrallyDisjoint S.koopmanZeroRep T.koopmanZeroRep) :
    Disjoint S T :=
  fun _ h ↦ h.eq_prod_of_crossOperator_zero (hd _ h.crossOperator_intertwines)

end Mixing
end
end

/-! ## Mixing.RigidRepresentations -/

section

namespace Mixing

open Filter Set TopologicalSpace
open scoped Topology

variable {G H : Type*} [CommGroup G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable [CompleteSpace H]

/-- Rigidity of an action requires one escaping sequence for all vectors. -/
def IsRigidRepresentation (U : G →* (H ≃ₗᵢ[ℂ] H)) : Prop :=
  ∃ g : ℕ → G, Tendsto g atTop cofinite ∧ ∀ x : H, IsRigidAlong U g x

/-- Whole-representation rigidity yields a single free idempotent acting as
the identity on every vector. -/
theorem exists_freeIdempotent_operator_eq_one_of_rigid
    (U : G →* (H ≃ₗᵢ[ℂ] H)) (h : IsRigidRepresentation U) :
    ∃ p ∈ freeIdempotentUltrafilters G, ultrafilterOperator U p = 1 := by
  obtain ⟨g, hg, hrigid⟩ := h
  let S := {p : Ultrafilter G | p ∈ freeUltrafilters G ∧ ultrafilterOperator U p = 1}
  have hS : S.Nonempty := by
    obtain ⟨p, hp⟩ := exists_ultrafilter_le (Filter.map g atTop)
    refine ⟨p, hp.trans hg, ?_⟩
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_left ℂ
    intro y
    have hlim : Tendsto (fun a : G ↦ inner ℂ y (U a x)) (Filter.map g atTop)
        (𝓝 (inner ℂ y x)) := Filter.tendsto_map'_iff.mpr (hrigid x y)
    exact tendsto_nhds_unique (tendsto_ultrafilterOperator_coeff U p y x) (hlim.mono_left hp)
  have hSclosed : IsClosed S := by
    change IsClosed (freeUltrafilters G ∩ {p | ultrafilterOperator U p = 1})
    apply isClosed_freeUltrafilters.inter
    have he : {p : Ultrafilter G | ultrafilterOperator U p = 1} =
        {p | ContinuousLinearMapWOT.ofCLM (ultrafilterOperator U p) =
          ContinuousLinearMapWOT.ofCLM (1 : H →L[ℂ] H)} := by
      ext p
      exact ⟨congrArg _, congrArg ContinuousLinearMapWOT.toCLM⟩
    rw [he]
    exact isClosed_eq (continuous_ultrafilterOperator_wot U) continuous_const
  have hmul : ∀ p ∈ S, ∀ q ∈ S, p * q ∈ S := by
    rintro p ⟨_, hp⟩ q ⟨hq, hq₁⟩
    refine ⟨mul_mem_freeUltrafilters hq, ?_⟩
    rw [ultrafilterOperator_mul, hp, hq₁, one_mul]
  obtain ⟨p, ⟨hp, hfix⟩, hidem⟩ :=
    exists_idempotent_in_compact_subsemigroup Ultrafilter.continuous_mul_left
      S hS hSclosed.isCompact hmul
  exact ⟨p, ⟨hp, hidem⟩, hfix⟩

/-- On a separable space, a free ultrafilter acting as the identity gives one
rigidity sequence for the whole representation. -/
theorem isRigidRepresentation_of_ultrafilterOperator_eq_one [Countable G] [SeparableSpace H]
    (U : G →* (H ≃ₗᵢ[ℂ] H)) (p : Ultrafilter G) (hp : p ∈ freeUltrafilters G)
    (h : ultrafilterOperator U p = 1) : IsRigidRepresentation U := by
  obtain ⟨e, he⟩ := exists_injective_nat G
  let _ : (cofinite : Filter G).IsCountablyGenerated := by
    rw [← he.comap_cofinite_eq, Nat.cofinite_eq_atTop]
    infer_instance
  let d := TopologicalSpace.denseSeq H
  let L : Filter G := cofinite ⊓ ⨅ n, comap (fun g ↦ U g (d n)) (𝓝 (d n))
  have hfix (n : ℕ) : ultrafilterOperator U p (d n) = d n := by rw [h]; rfl
  have hpL : (p : Filter G) ≤ L := le_inf hp <| le_iInf fun n ↦
    (tendsto_orbit_of_ultrafilter_fixed U p (d n) (hfix n)).le_comap
  let _ : NeBot L := neBot_of_le hpL
  obtain ⟨g, hg⟩ := Filter.exists_seq_tendsto L
  refine ⟨g, hg.mono_right inf_le_left, ?_⟩
  have hd (n : ℕ) : Tendsto (fun k ↦ U (g k) (d n)) atTop (𝓝 (d n)) :=
    tendsto_comap.comp (hg.mono_right (inf_le_right.trans (iInf_le _ n)))
  intro x y
  have hnorm : Tendsto (fun k ↦ U (g k) x) atTop (𝓝 x) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨n, hn⟩ := Metric.denseRange_iff.mp (TopologicalSpace.denseRange_denseSeq H) x
      (ε / 3) (by positivity)
    change dist x (d n) < ε / 3 at hn
    filter_upwards [Metric.tendsto_nhds.mp (hd n) (ε / 3) (by positivity)] with k hk
    calc
      dist (U (g k) x) x ≤ dist (U (g k) x) (U (g k) (d n)) +
          dist (U (g k) (d n)) (d n) + dist (d n) x := dist_triangle4 _ _ _ _
      _ < ε := by
        rw [(U (g k)).isometry.dist_eq, dist_comm (d n) x]
        linarith
  exact ((InnerProductSpace.toDual ℂ H y).continuous.tendsto x).comp hnorm

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The forward implication in Theorem 1.1(iii). -/
theorem disjoint_rigid_of_mildlyMixing [Countable G]
    (S : System G X) (T : System G Y)
    (hMix : IsMildlyMixing S.koopmanZeroRep) (hRigid : IsRigidRepresentation T.koopmanRep) :
    Disjoint S T := by
  obtain ⟨p, hp, hId⟩ := exists_freeIdempotent_operator_eq_one_of_rigid T.koopmanRep hRigid
  have hz := (isMildlyMixing_iff_isUMixing_freeIdempotents S.koopmanZeroRep).mp hMix p hp
  have hsub : Intertwines T.koopmanZeroRep T.koopmanRep (meanZero T.measure).subtypeL :=
    fun _ _ ↦ rfl
  have hf : ultrafilterOperator T.koopmanZeroRep p = 1 := by
    apply ContinuousLinearMap.ext
    intro f
    apply Subtype.ext
    exact (hsub.ultrafilter p f).trans (by rw [hId]; rfl)
  have hd := spectrallyDisjoint_of_ultrafilterOperator_injective
    T.koopmanZeroRep S.koopmanZeroRep p (by rw [hf]; exact fun _ _ he ↦ he) hz
  exact disjoint_of_spectrallyDisjoint hd.symm

end Mixing
end

/-! ## Mixing.FactorJoiningLift -/

section
noncomputable section

namespace Mixing

open Filter MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory

variable {G X X' Y Z : Type*} [Group G]
variable [MeasurableSpace X] [MeasurableSpace X'] [MeasurableSpace Y] [MeasurableSpace Z]

private theorem act_inv_act (S : System G X) (g : G) (x : X) :
    S.act g⁻¹ (S.act g x) = x := by
  change (S.act g⁻¹ ∘ S.act g) x = x
  rw [← S.act_mul, inv_mul_cancel, S.act_one]
  rfl

variable [StandardBorelSpace X] [Nonempty X]
variable {T : System G X} {T' : System G X'}

/-- The conditional law of the extension over a factor point. -/
def FactorMap.conditionalKernel (f : FactorMap T T') : Kernel X' X :=
  (coordinateGraph T.measure f.toFun).condKernel

instance (f : FactorMap T T') : IsMarkovKernel f.conditionalKernel :=
  inferInstanceAs (IsMarkovKernel (coordinateGraph T.measure f.toFun).condKernel)

/-- The joint law of the factor and extension disintegrates over the factor measure. -/
theorem FactorMap.compProd_conditionalKernel (f : FactorMap T T') :
    T'.measure ⊗ₘ f.conditionalKernel = coordinateGraph T.measure f.toFun := by
  have hfst : (coordinateGraph T.measure f.toFun).fst = T'.measure :=
    (coordinateGraph_fst _ f.preserves.measurable).trans f.preserves.map_eq
  rw [← hfst]
  unfold FactorMap.conditionalKernel
  exact (coordinateGraph T.measure f.toFun).disintegrate _

/-- Integrating the conditional laws recovers the extension measure. -/
theorem FactorMap.comp_conditionalKernel (f : FactorMap T T') :
    f.conditionalKernel ∘ₘ T'.measure = T.measure := by
  rw [← Measure.snd_compProd, f.compProd_conditionalKernel,
    coordinateGraph_snd _ f.preserves.measurable]

/-- Almost every conditional law is supported on its own fibre. -/
theorem FactorMap.ae_conditionalKernel_fibre [MeasurableEq X'] (f : FactorMap T T') :
    ∀ᵐ y ∂T'.measure, ∀ᵐ x ∂f.conditionalKernel y, f.toFun x = y := by
  apply Measure.ae_ae_of_ae_compProd (p := fun w => f.toFun w.2 = w.1)
  rw [f.compProd_conditionalKernel]
  apply (ae_map_iff (f.preserves.measurable.prodMk measurable_id).aemeasurable
    (measurableSet_eq_fun (f.preserves.measurable.comp measurable_snd) measurable_fst)).2
  exact Eventually.of_forall fun _ => rfl

/-- Applying the extension action transports conditional laws along the factor action. -/
theorem FactorMap.ae_conditionalKernel_equivariant (f : FactorMap T T') (g : G) :
    ∀ᵐ y ∂T'.measure,
      (f.conditionalKernel y).map (T.act g) = f.conditionalKernel (T'.act g y) := by
  let κ := f.conditionalKernel
  let ρ := coordinateGraph T.measure f.toFun
  let I := Prod.map (id : X' → X') (T.act g)
  let J := Prod.map (T'.act g⁻¹) (id : X → X)
  have hI : Measurable I := measurable_id.prodMap (T.preserves g).measurable
  have hJ : Measurable J := (T'.preserves g⁻¹).measurable.prodMap measurable_id
  have hAct : Measurable (T'.prodAct T g) :=
    (T'.preserves g).measurable.prodMap (T.preserves g).measurable
  have hgraph : Measurable (fun x : X => (f.toFun x, x)) :=
    f.preserves.measurable.prodMk measurable_id
  have hρInv : ρ.map (T'.prodAct T g) = ρ := by
    change (T.measure.map fun x => (f.toFun x, x)).map (T'.prodAct T g) = _
    rw [Measure.map_map hAct hgraph]
    have hcomm : T'.prodAct T g ∘ (fun x => (f.toFun x, x)) =
        (fun x => (f.toFun x, x)) ∘ T.act g := by
      funext x
      exact Prod.ext (congrFun (f.equivariant g).symm x) rfl
    rw [hcomm, ← Measure.map_map hgraph (T.preserves g).measurable, (T.preserves g).map_eq]
    rfl
  have hIJ : ρ.map I = ρ.map J := by
    have hcomp : J ∘ T'.prodAct T g = I := by
      funext w
      exact Prod.ext (act_inv_act T' g w.1) rfl
    rw [← hcomp, ← Measure.map_map hJ hAct, hρInv]
  have hLeft : ρ.map I = T'.measure ⊗ₘ κ.map (T.act g) := by
    have hρ : T'.measure ⊗ₘ κ = ρ := f.compProd_conditionalKernel
    rw [← hρ]
    apply Measure.ext_prod
    intro A B hA hB
    rw [Measure.map_apply hI (hA.prod hB)]
    change (T'.measure ⊗ₘ κ) (A ×ˢ ((T.act g) ⁻¹' B)) = _
    rw [Measure.compProd_apply_prod hA ((T.preserves g).measurable hB),
      Measure.compProd_apply_prod hA hB]
    simp_rw [Kernel.map_apply' _ (T.preserves g).measurable _ hB]
  have hRight : ρ.map J = T'.measure ⊗ₘ κ.comap (T'.act g) (T'.preserves g).measurable := by
    have hρ : T'.measure ⊗ₘ κ = ρ := f.compProd_conditionalKernel
    rw [← hρ]
    apply Measure.ext_prod
    intro A B hA hB
    rw [Measure.map_apply hJ (hA.prod hB)]
    change (T'.measure ⊗ₘ κ) (((T'.act g⁻¹) ⁻¹' A) ×ˢ B) = _
    rw [Measure.compProd_apply_prod ((T'.preserves g⁻¹).measurable hA) hB,
      Measure.compProd_apply_prod hA hB, ← lintegral_indicator ((T'.preserves g⁻¹).measurable hA),
      ← lintegral_indicator hA]
    let F := ((T'.act g⁻¹) ⁻¹' A).indicator (fun y => κ y B)
    calc
      ∫⁻ y, F y ∂T'.measure = ∫⁻ y, F (T'.act g y) ∂T'.measure :=
        ((T'.preserves g).lintegral_comp
          ((κ.measurable_coe hB).indicator ((T'.preserves g⁻¹).measurable hA))).symm
      _ = _ := by
        apply lintegral_congr
        intro y
        by_cases hy : y ∈ A <;>
          simp [F, Set.mem_preimage, act_inv_act, hy, Kernel.comap_apply]
  have heq : T'.measure ⊗ₘ κ.map (T.act g) =
      T'.measure ⊗ₘ κ.comap (T'.act g) (T'.preserves g).measurable :=
    hLeft.symm.trans (hIJ.trans hRight)
  filter_upwards [Kernel.ae_eq_of_compProd_eq heq] with y hy
  simpa only [Kernel.map_apply κ (T.preserves g).measurable, Kernel.comap_apply] using hy

/-- Every joining of a factor with a third system lifts to a joining of the
extension with that system. The lift uses the conditional law of the extension. -/
theorem FactorMap.exists_joining_lift [MeasurableEq X'] (f : FactorMap T T')
    {R : System G Y} {σ : Measure (X' × Y)} (hσ : IsJoining T' R σ) :
    ∃ τ, IsJoining T R τ ∧ τ.map (Prod.map f.toFun id) = σ := by
  let := hσ.probability
  let κ := f.conditionalKernel
  let K : Kernel (X' × Y) (X × Y) := κ ∥ₖ Kernel.id
  have hK (w : X' × Y) : K w = (κ w.1).prod (Measure.dirac w.2) := by
    rw [Kernel.parallelComp_apply, Kernel.id_apply]
  let τ := K ∘ₘ σ
  have hfst : τ.map Prod.fst = T.measure := by
    rw [Measure.map_comp _ _ measurable_fst]
    have hfirst (w : X' × Y) : (K.map Prod.fst) w = κ w.1 := by
      rw [Kernel.map_apply K measurable_fst, hK, Measure.map_fst_prod, measure_univ, one_smul]
    calc
      (K.map Prod.fst) ∘ₘ σ = κ ∘ₘ (σ.map Prod.fst) := by
        rw [Measure.bind_map measurable_fst.aemeasurable κ.aemeasurable]
        congr
        exact funext hfirst
      _ = T.measure := hσ.fst.map_eq ▸ f.comp_conditionalKernel
  have hsnd : τ.map Prod.snd = R.measure := by
    rw [Measure.map_comp _ _ measurable_snd]
    have hsecond (w : X' × Y) : (K.map Prod.snd) w = Measure.dirac w.2 := by
      rw [Kernel.map_apply K measurable_snd, hK, Measure.map_snd_prod, measure_univ, one_smul]
    calc
      (K.map Prod.snd) ∘ₘ σ = (σ.map Prod.snd).bind Measure.dirac := by
        rw [Measure.bind_map measurable_snd.aemeasurable Measure.measurable_dirac.aemeasurable]
        congr
        exact funext hsecond
      _ = R.measure := Measure.bind_dirac.trans hσ.snd.map_eq
  have hinv (g : G) : MeasurePreserving (T.prodAct R g) τ τ := by
    have hact : Measurable (T.prodAct R g) :=
      (T.preserves g).measurable.prodMap (R.preserves g).measurable
    refine ⟨hact, ?_⟩
    rw [Measure.map_comp _ _ hact]
    let L := K.comap (T'.prodAct R g) (hσ.invariant g).measurable
    have heq : ∀ᵐ w ∂σ, K.map (T.prodAct R g) w = L w := by
      filter_upwards [hσ.fst.quasiMeasurePreserving.ae (f.ae_conditionalKernel_equivariant g)]
        with w hw
      rw [Kernel.map_apply K hact, Kernel.comap_apply, hK, hK]
      change ((κ w.1).prod (Measure.dirac w.2)).map (Prod.map (T.act g) (R.act g)) =
        (κ (T'.act g w.1)).prod (Measure.dirac (R.act g w.2))
      rw [← Measure.map_prod_map _ _ (T.preserves g).measurable (R.preserves g).measurable,
        Measure.map_dirac' (R.preserves g).measurable, hw]
    calc
      (K.map (T.prodAct R g)) ∘ₘ σ = L ∘ₘ σ := Measure.comp_congr heq
      _ = K ∘ₘ σ := by
        change σ.bind (fun w => K (T'.prodAct R g w)) = σ.bind K
        rw [← Measure.bind_map (hσ.invariant g).measurable.aemeasurable K.aemeasurable,
          (hσ.invariant g).map_eq]
  refine ⟨τ, ⟨inferInstanceAs (IsProbabilityMeasure (K ∘ₘ σ)), ⟨measurable_fst, hfst⟩,
    ⟨measurable_snd, hsnd⟩, hinv⟩, ?_⟩
  have hπ : Measurable (Prod.map f.toFun (id : Y → Y)) :=
    f.preserves.measurable.prodMap measurable_id
  rw [Measure.map_comp _ _ hπ]
  have heq : ∀ᵐ w ∂σ, (K.map (Prod.map f.toFun (id : Y → Y))) w = Measure.dirac w := by
    filter_upwards [hσ.fst.quasiMeasurePreserving.ae f.ae_conditionalKernel_fibre] with w hw
    rw [Kernel.map_apply K hπ, hK,
      ← Measure.map_prod_map _ _ f.preserves.measurable measurable_id, Measure.map_id,
      Measure.map_congr (show f.toFun =ᵐ[κ w.1] fun _ => w.1 from hw), Measure.map_const,
      measure_univ, one_smul, Measure.dirac_prod_dirac]
  calc
    (K.map (Prod.map f.toFun (id : Y → Y))) ∘ₘ σ = σ.bind Measure.dirac :=
      Measure.bind_congr_right heq
    _ = σ := Measure.bind_dirac

/-- The multiplier property descends to factors. The joinings in the
definition are lifted twice, once for each joining coordinate. -/
theorem FactorMap.disjoint_joining_of_extension [StandardBorelSpace X'] [StandardBorelSpace Y]
    [Nonempty Y] (f : FactorMap T T') {S : System G Y} {R : System G Z}
    (hMult : ∀ (τ : Measure (X × Y)) (hτ : IsJoining T S τ), Disjoint hτ.system R)
    {σ : Measure (X' × Y)} (hσ : IsJoining T' S σ) : Disjoint hσ.system R := by
  obtain ⟨τ, hτ, hpush⟩ := f.exists_joining_lift hσ
  let F : FactorMap hτ.system hσ.system :=
    ⟨Prod.map f.toFun id, ⟨f.preserves.measurable.prodMap measurable_id, hpush⟩,
      fun g => by
        funext w
        exact Prod.ext (congrFun (f.equivariant g) w.1) rfl⟩
  intro ξ hξ
  obtain ⟨ξ', hξ', hξpush⟩ := F.exists_joining_lift hξ
  calc
    ξ = ξ'.map (Prod.map F.toFun id) := hξpush.symm
    _ = (τ.prod R.measure).map (Prod.map F.toFun id) :=
      congrArg (Measure.map (Prod.map F.toFun id)) (hMult τ hτ ξ' hξ')
    _ = σ.prod R.measure := (F.preserves.prod (MeasurePreserving.id R.measure)).map_eq

section GeneratedMultipliers

variable {Γ : Type*} [CommGroup Γ] [StandardBorelSpace X'] [StandardBorelSpace Y] [Nonempty Y]
variable {T₀ : System Γ X} {T₁ : System Γ X'} {S : System Γ Y} {R : System Γ Z}

/-- Corollary 7(i). Every factor of a U-generated system is a multiplier for
U-mixing systems. In the paper, those factors constitute the characteristic
closure of the class of U-generated systems. -/
theorem corollary7_i (f : FactorMap T₀ T₁) {U : Set (Ultrafilter Γ)}
    (hGen : T₀.IsUGenerated U) (hMix : R.IsUMixing U) (hDisjoint : Disjoint S R)
    {σ : Measure (X' × Y)} (hσ : IsJoining T₁ S σ) : Disjoint hσ.system R :=
  f.disjoint_joining_of_extension
    (fun _ hτ => System.disjoint_joining_of_isUGenerated hτ hGen hMix hDisjoint) hσ

/-- The strongly mixing specialization of Corollary 7(i). -/
theorem corollary7_i_stronglyMixing (f : FactorMap T₀ T₁)
    (hGen : T₀.IsUGenerated (freeUltrafilters Γ))
    (hMix : IsStronglyMixing R.koopmanZeroRep) (hDisjoint : Disjoint S R)
    {σ : Measure (X' × Y)} (hσ : IsJoining T₁ S σ) : Disjoint hσ.system R :=
  corollary7_i f hGen ((isStronglyMixing_iff_isUMixing_free _).1 hMix) hDisjoint hσ

/-- First inclusion in Corollary 7(ii). A rigid system is generated by the
free idempotents, so it also belongs to the class of factors of such systems. -/
theorem corollary7_ii_rigid_generated (V : System Γ Z)
    (hRigid : IsRigidRepresentation V.koopmanRep) :
    V.IsUGenerated (freeIdempotentUltrafilters Γ) := by
  obtain ⟨p, hp, he⟩ := exists_freeIdempotent_operator_eq_one_of_rigid V.koopmanRep hRigid
  apply V.isUGenerated_of_koopmanIsUGenerated
  unfold IsUGenerated
  apply top_unique
  intro x _
  apply (Submodule.span ℂ _).le_topologicalClosure
  apply Submodule.subset_span
  apply Set.mem_iUnion.2
  refine ⟨⟨p, hp⟩, x, ?_⟩
  rw [he]
  rfl

/-- Second inclusion in Corollary 7(ii). Factors of systems generated by the
free idempotents are multipliers for mildly mixing systems. -/
theorem corollary7_ii [Countable Γ] (f : FactorMap T₀ T₁)
    (hGen : T₀.IsUGenerated (freeIdempotentUltrafilters Γ))
    (hMix : IsMildlyMixing R.koopmanZeroRep) (hDisjoint : Disjoint S R)
    {σ : Measure (X' × Y)} (hσ : IsJoining T₁ S σ) : Disjoint hσ.system R :=
  corollary7_i f hGen ((isMildlyMixing_iff_isUMixing_freeIdempotents _).1 hMix) hDisjoint hσ

end GeneratedMultipliers

end Mixing
end
end

/-! ## Mixing.CompactNames -/

/-
Copyright (c) 2026 Sohail Farhangi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sohail Farhangi
-/




section
noncomputable section

namespace Mixing

open Function MeasureTheory MeasurableSpace Set TopologicalSpace

variable {G X : Type*} [Group G] [MeasurableSpace X]

/-- The compact space of Boolean orbit names for a countable group. -/
abbrev CompactNames (G : Type*) := G × ℕ → Bool

/-- Send each point to the orbit names of the measurable generators. -/
def System.compactName [CountablyGenerated X] (S : System G X) (x : X) : CompactNames G :=
  fun i ↦ mapNatBool X (S.act i.1 x) i.2

theorem System.measurable_compactName [CountablyGenerated X] (S : System G X) :
    Measurable S.compactName := by
  apply Measurable.of_eval
  intro i
  exact (measurable_pi_apply i.2).comp ((measurable_mapNatBool (α := X)).comp
    (S.preserves i.1).measurable)

theorem System.injective_compactName [CountablyGenerated X] [SeparatesPoints X]
    (S : System G X) : Injective S.compactName := by
  intro x y he
  apply injective_mapNatBool X
  funext n
  have h := congrFun he (1, n)
  change mapNatBool X (S.act 1 x) n = mapNatBool X (S.act 1 y) n at h
  simpa only [S.act_one, id_eq] using h

/-- The right shift on the group coordinate of an orbit name. -/
def compactNameShift (g : G) (u : CompactNames G) : CompactNames G :=
  fun i ↦ u (i.1 * g, i.2)

theorem continuous_compactNameShift (g : G) : Continuous (compactNameShift g) := by
  apply continuous_pi
  intro i
  exact continuous_apply (i.1 * g, i.2)

theorem System.compactName_equivariant [CountablyGenerated X] (S : System G X) (g : G) :
    S.compactName ∘ S.act g = compactNameShift g ∘ S.compactName := by
  funext x i
  change mapNatBool X (S.act i.1 (S.act g x)) i.2 =
    mapNatBool X (S.act (i.1 * g) x) i.2
  rw [S.act_mul]
  rfl

/-- A compact continuous-action model equipped with the measure carried by the
orbit naming map of a standard probability system. -/
def System.compactNameSystem [CountablyGenerated X] (S : System G X) :
    System G (CompactNames G) where
  measure := S.measure.map S.compactName
  probability := (Measure.isProbabilityMeasure_map_iff S.measurable_compactName.aemeasurable).2
    S.probability
  act := compactNameShift
  act_one := by funext u i; simp [compactNameShift]
  act_mul := by intro g h; funext u i; simp [compactNameShift, mul_assoc]
  preserves g := by
    have hm : Measurable (compactNameShift g) := Measurable.of_eval fun i ↦
      measurable_pi_apply (i.1 * g, i.2)
    refine ⟨hm, ?_⟩
    rw [Measure.map_map hm S.measurable_compactName, ← S.compactName_equivariant g,
      ← Measure.map_map S.measurable_compactName (S.preserves g).measurable, (S.preserves g).map_eq]

def System.compactNameFactor [CountablyGenerated X] (S : System G X) :
    FactorMap S S.compactNameSystem :=
  ⟨S.compactName, ⟨S.measurable_compactName, rfl⟩, S.compactName_equivariant⟩

theorem System.measurableEmbedding_compactName [Countable G] [StandardBorelSpace X]
    (S : System G X) : MeasurableEmbedding S.compactName :=
  S.measurable_compactName.measurableEmbedding S.injective_compactName

end Mixing
end
end

/-! ## Mixing.JoiningEmbeddings -/

/-
Copyright (c) 2026 Sohail Farhangi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sohail Farhangi
-/




section
noncomputable section

namespace Mixing

open Filter MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory

variable {G X X' Y Y' Z : Type*} [Group G]
  [MeasurableSpace X] [MeasurableSpace X'] [MeasurableSpace Y]
  [MeasurableSpace Y'] [MeasurableSpace Z]

/-- If equivariant embeddings take a measure to a joining of the image
systems, the original measure is a joining. -/
theorem FactorMap.isJoining_of_map_of_embeddings
    {S : System G X} {S' : System G X'} {T : System G Y} {T' : System G Y'}
    (F : FactorMap S S') (J : FactorMap T T')
    (hF : MeasurableEmbedding F.toFun) (hJ : MeasurableEmbedding J.toFun)
    {μ : Measure (X × Y)} (h : IsJoining S' T' (μ.map (Prod.map F.toFun J.toFun))) :
    IsJoining S T μ := by
  let e := Prod.map F.toFun J.toFun
  have he : MeasurableEmbedding e := hF.prodMap hJ
  have hp := h.probability
  have hμ : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff
    he.measurable.aemeasurable).1 hp
  have hleft : MeasurePreserving Prod.fst μ S.measure := by
    refine ⟨measurable_fst, hF.map_injective ?_⟩
    rw [F.preserves.map_eq, Measure.map_map hF.measurable measurable_fst]
    have hMap := h.fst.map_eq
    rw [Measure.map_map measurable_fst he.measurable] at hMap
    exact hMap
  have hright : MeasurePreserving Prod.snd μ T.measure := by
    refine ⟨measurable_snd, hJ.map_injective ?_⟩
    rw [J.preserves.map_eq, Measure.map_map hJ.measurable measurable_snd]
    have hMap := h.snd.map_eq
    rw [Measure.map_map measurable_snd he.measurable] at hMap
    exact hMap
  refine ⟨hμ, hleft, hright, fun g ↦ ⟨(S.preserves g).measurable.prodMap
    (T.preserves g).measurable, he.map_injective ?_⟩⟩
  have hg : Measurable (S.prodAct T g) := (S.preserves g).measurable.prodMap (T.preserves g).measurable
  have hg' : Measurable (S'.prodAct T' g) := (h.invariant g).measurable
  have hcomp : e ∘ S.prodAct T g = S'.prodAct T' g ∘ e := by
    funext w
    exact Prod.ext (congrFun (F.equivariant g) w.1) (congrFun (J.equivariant g) w.2)
  have hinv := (h.invariant g).map_eq
  rw [Measure.map_map hg' he.measurable] at hinv
  rw [Measure.map_map he.measurable hg, hcomp]
  exact hinv

/-- Marginals supported on embedded coordinate spaces force a measure to be
supported on the product of the embedded spaces. -/
theorem ae_mem_range_prodMap_of_map_marginals
    {f : X → X'} {g : Y → Y'} (hf : MeasurableEmbedding f) (hg : MeasurableEmbedding g)
    {μ : Measure (X' × Y')} {σ : Measure X} {τ : Measure Y}
    (hfst : μ.map Prod.fst = σ.map f) (hsnd : μ.map Prod.snd = τ.map g) :
    ∀ᵐ w ∂μ, w ∈ Set.range (Prod.map f g) := by
  have hf' : ∀ᵐ x ∂σ.map f, x ∈ Set.range f :=
    (hf.ae_map_iff).mpr (ae_of_all _ fun _ ↦ mem_range_self _)
  have hg' : ∀ᵐ y ∂τ.map g, y ∈ Set.range g :=
    (hg.ae_map_iff).mpr (ae_of_all _ fun _ ↦ mem_range_self _)
  have h₁ := (ae_map_iff measurable_fst.aemeasurable hf.measurableSet_range).mp (hfst ▸ hf')
  have h₂ := (ae_map_iff measurable_snd.aemeasurable hg.measurableSet_range).mp (hsnd ▸ hg')
  filter_upwards [h₁, h₂] with w hw₁ hw₂
  exact range_prodMap.symm ▸ (show w ∈ Set.range f ×ˢ Set.range g from ⟨hw₁, hw₂⟩)

/-- Disjointness is invariant under equivariant measure-preserving embeddings. -/
theorem FactorMap.disjoint_iff_of_embeddings
    {S : System G X} {S' : System G X'} {T : System G Y} {T' : System G Y'}
    (F : FactorMap S S') (J : FactorMap T T')
    (hF : MeasurableEmbedding F.toFun) (hJ : MeasurableEmbedding J.toFun) :
    Disjoint S T ↔ Disjoint S' T' := by
  let e := Prod.map F.toFun J.toFun
  have he := hF.prodMap hJ
  have hprod : (S.measure.prod T.measure).map e = S'.measure.prod T'.measure := by
    rw [← F.preserves.map_eq, ← J.preserves.map_eq]
    exact (Measure.map_prod_map S.measure T.measure hF.measurable hJ.measurable).symm
  constructor
  · intro hd μ hμ
    have hs : ∀ᵐ w ∂μ, w ∈ Set.range e :=
      ae_mem_range_prodMap_of_map_marginals hF hJ
        (hμ.fst.map_eq.trans F.preserves.map_eq.symm) (hμ.snd.map_eq.trans J.preserves.map_eq.symm)
    have hmap : (μ.comap e).map e = μ :=
      (he.map_comap μ).trans (Measure.restrict_eq_self_of_ae_mem hs)
    have hJoin : IsJoining S T (μ.comap e) :=
      F.isJoining_of_map_of_embeddings J hF hJ (hmap.symm ▸ hμ)
    rw [← hmap, hd _ hJoin, hprod]
  · intro hd μ hμ
    apply he.map_injective
    exact (hd _ (hμ.map F J)).trans hprod.symm

/-- A kernel supported almost everywhere on an embedded set has a Markov
kernel lift, with an arbitrary probability value chosen on the exceptional set. -/
theorem exists_markovKernel_lift_of_ae_mem_range {f : X → X'} (hf : MeasurableEmbedding f)
    (ν : Measure Z) (κ : Kernel Z X') [IsMarkovKernel κ]
    (μ₀ : Measure X) [IsProbabilityMeasure μ₀]
    (hκ : ∀ᵐ z ∂ν, ∀ᵐ x ∂κ z, x ∈ Set.range f) :
    ∃ η : Kernel Z X, IsMarkovKernel η ∧ ∀ᵐ z ∂ν, (η z).map f = κ z := by
  classical
  let U := {z | κ z (Set.range f) = 1}
  have hU : MeasurableSet U := (κ.measurable_coe hf.measurableSet_range)
    (measurableSet_singleton 1)
  let η := Kernel.piecewise hU (κ.comapRight hf) (Kernel.const Z μ₀)
  have hMarkov : IsMarkovKernel η := by
    refine ⟨fun z ↦ ⟨?_⟩⟩
    rw [Kernel.piecewise_apply']
    by_cases hz : z ∈ U
    · rw [ite_eq_left hz, Kernel.comapRight_apply' κ hf z .univ, image_univ]
      exact hz
    · simp [hz]
  refine ⟨η, hMarkov, ?_⟩
  filter_upwards [hκ] with z hz
  have hzU : z ∈ U := by
    change κ z (Set.range f) = 1
    have hh := congrArg (fun m : Measure X' ↦ m Set.univ)
      (Measure.restrict_eq_self_of_ae_mem hz)
    rwa [Measure.restrict_apply_univ, measure_univ] at hh
  rw [Kernel.piecewise_apply, ite_eq_left hzU, Kernel.comapRight_apply,
    hf.map_comap, Measure.restrict_eq_self_of_ae_mem hz]

end Mixing
end
end

/-! ## Mixing.KernelIndependentCopies -/

/-
Copyright (c) 2026 Sohail Farhangi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sohail Farhangi
-/






section
noncomputable section

namespace Mixing

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal ProbabilityTheory Topology

variable {Z Y Y' : Type*} [MeasurableSpace Z] [MeasurableSpace Y] [MeasurableSpace Y']

/-- The kernel for countably many conditionally independent samples from a
probability kernel. Measurability is checked first on finite rectangles. -/
def independentCopies (κ : Kernel Z Y) [IsMarkovKernel κ] : Kernel Z (ℕ → Y) where
  toFun z := Measure.infinitePi (fun _ : ℕ ↦ κ z)
  measurable' := by
    apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      generateFrom_squareCylinders.symm
      (isPiSystem_squareCylinders (fun _ : ℕ ↦ by
        intro a ha b hb _
        exact ha.inter hb) (fun _ ↦ .univ))
    rintro _ ⟨s, t, ht, rfl⟩
    have h (i : ℕ) : MeasurableSet (t i) := ht i (mem_univ i)
    simp_rw [Measure.infinitePi_pi _ (fun i _ ↦ h i)]
    exact s.measurable_prod fun i _ ↦ κ.measurable_coe (h i)

instance (κ : Kernel Z Y) [IsMarkovKernel κ] : IsMarkovKernel (independentCopies κ) :=
  ⟨fun z ↦ by
    change IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ ↦ κ z))
    infer_instance⟩

theorem independentCopies_map_eval (κ : Kernel Z Y) [IsMarkovKernel κ]
    (z : Z) (i : ℕ) : (independentCopies κ z).map (fun y ↦ y i) = κ z :=
  Measure.infinitePi_map_eval _ i

/-- Independent copies commute with coordinatewise pushforward. -/
theorem independentCopies_map_pi (κ : Kernel Z Y) [IsMarkovKernel κ]
    {f : Y → Y'} (hf : Measurable f) (z : Z) :
    (independentCopies κ z).map (fun w i ↦ f (w i)) =
      Measure.infinitePi (fun _ : ℕ ↦ (κ z).map f) :=
  Measure.infinitePi_map_pi _ (fun _ ↦ hf)

/-- A sample mean of bounded measurable real observations. -/
def independentSampleMean (f : Y → ℝ) (n : ℕ) (w : ℕ → Y) : ℝ :=
  (∑ i ∈ Finset.range n, f (w i)) / n

/-- Conditional strong law for the independent copies of a kernel. -/
theorem ae_independentSampleMean (κ : Kernel Z Y) [IsMarkovKernel κ] (z : Z)
    (f : Y → ℝ) (hf : Measurable f) (hInt : Integrable f (κ z)) :
    ∀ᵐ w ∂independentCopies κ z,
      Tendsto (fun n ↦ independentSampleMean f n w) atTop (𝓝 (∫ y, f y ∂κ z)) := by
  let P := independentCopies κ z
  let X (i : ℕ) (w : ℕ → Y) := f (w i)
  have hMap (i : ℕ) : MeasurePreserving (fun w : ℕ → Y ↦ w i) P (κ z) :=
    ⟨measurable_pi_apply i, independentCopies_map_eval κ z i⟩
  have hX (i : ℕ) : Measurable (X i) := hf.comp (hMap i).measurable
  have hInd : iIndepFun X P := iIndepFun_infinitePi (X := fun _ y ↦ f y) (fun _ ↦ hf)
  have hIdent (i : ℕ) : IdentDistrib (X i) (X 0) P P := by
    refine ⟨(hX i).aemeasurable, (hX 0).aemeasurable, ?_⟩
    change P.map (f ∘ fun w : ℕ → Y ↦ w i) = P.map (f ∘ fun w : ℕ → Y ↦ w 0)
    rw [← Measure.map_map hf (hMap i).measurable, ← Measure.map_map hf (hMap 0).measurable,
      (hMap i).map_eq, (hMap 0).map_eq]
  have hLaw := strong_law_ae_real X ((hMap 0).integrable_comp_of_integrable hInt)
    (fun i j hij ↦ hInd.indepFun hij) hIdent
  have hExpect : ∫ w, X 0 w ∂P = ∫ y, f y ∂κ z := by
    rw [← (hMap 0).map_eq]
    exact (integral_map (hMap 0).measurable.aemeasurable hf.aestronglyMeasurable).symm
  rwa [hExpect] at hLaw

end Mixing
end
end

/-! ## Mixing.ConditionalCopiesSystem -/

/-
Copyright (c) 2026 Sohail Farhangi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sohail Farhangi
-/




section
noncomputable section

namespace Mixing

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

variable {G X Y : Type*} [Group G] [MeasurableSpace X] [MeasurableSpace Y]
  [StandardBorelSpace X] [StandardBorelSpace Y] [Nonempty X] [Nonempty Y]
  {S : System G X} {T : System G Y} {μ : Measure (X × Y)}

namespace IsJoining

/-- Conditional distribution of the second coordinate given the first. -/
def conditionalSecond (h : IsJoining S T μ) : Kernel X Y :=
  h.fstFactor.conditionalKernel.map Prod.snd

instance (h : IsJoining S T μ) : IsMarkovKernel h.conditionalSecond :=
  Kernel.IsMarkovKernel.map _ measurable_snd

theorem conditionalSecond_barycenter (h : IsJoining S T μ) :
    h.conditionalSecond ∘ₘ S.measure = T.measure := by
  rw [conditionalSecond, ← Measure.map_comp _ _ measurable_snd,
    h.fstFactor.comp_conditionalKernel]
  exact h.snd.map_eq

theorem conditionalSecond_equivariant (h : IsJoining S T μ) (g : G) :
    ∀ᵐ x ∂S.measure, (h.conditionalSecond x).map (T.act g) =
      h.conditionalSecond (S.act g x) := by
  filter_upwards [h.fstFactor.ae_conditionalKernel_equivariant g] with x hx
  let η := h.fstFactor.conditionalKernel
  change (η x).map (S.prodAct T g) = η (S.act g x) at hx
  have hcomp : T.act g ∘ (Prod.snd : X × Y → Y) = Prod.snd ∘ S.prodAct T g := rfl
  simp only [conditionalSecond, Kernel.map_apply _ measurable_snd]
  change ((η x).map Prod.snd).map (T.act g) = (η (S.act g x)).map Prod.snd
  rw [Measure.map_map (T.preserves g).measurable measurable_snd, hcomp,
    ← Measure.map_map measurable_snd (h.invariant g).measurable, hx]

/-- Recover the joining by integrating its conditional second marginals. -/
theorem compProd_conditionalSecond (h : IsJoining S T μ) :
    S.measure ⊗ₘ h.conditionalSecond = μ := by
  let η := h.fstFactor.conditionalKernel
  have hGraph : S.measure ⊗ₘ η = coordinateGraph μ Prod.fst :=
    h.fstFactor.compProd_conditionalKernel
  apply Measure.ext_prod
  intro A B hA hB
  have hm : Measurable (fun w : X × Y ↦ (w.1, w)) := measurable_fst.prodMk measurable_id
  rw [Measure.compProd_apply_prod hA hB]
  simp only [conditionalSecond, Kernel.map_apply' _ measurable_snd _ hB]
  rw [← Measure.compProd_apply_prod hA (measurable_snd hB), hGraph,
    coordinateGraph, Measure.map_apply hm (hA.prod (measurable_snd hB))]
  rfl

/-- Countable relatively independent samples of the second coordinate over
the first coordinate. The base coordinate is integrated out. -/
def independentCopiesSystem (h : IsJoining S T μ) : System G (ℕ → Y) where
  measure := independentCopies h.conditionalSecond ∘ₘ S.measure
  probability := inferInstance
  act g w i := T.act g (w i)
  act_one := by funext w i; rw [T.act_one]; rfl
  act_mul g k := by funext w i; exact congrFun (T.act_mul g k) (w i)
  preserves g := by
    let K := independentCopies h.conditionalSecond
    let t (w : ℕ → Y) (i : ℕ) := T.act g (w i)
    have ht : Measurable t := Measurable.of_eval fun i ↦
      (T.preserves g).measurable.comp (measurable_pi_apply i)
    refine ⟨ht, ?_⟩
    change (K ∘ₘ S.measure).map t = K ∘ₘ S.measure
    rw [Measure.map_comp _ _ ht]
    calc
      _ = K.comap (S.act g) (S.preserves g).measurable ∘ₘ S.measure := by
        apply Measure.bind_congr_right
        filter_upwards [h.conditionalSecond_equivariant g] with x hx
        rw [Kernel.map_apply K ht, Kernel.comap_apply, independentCopies_map_pi _ (T.preserves g).measurable,
          hx]
        rfl
      _ = K ∘ₘ S.measure.map (S.act g) := by
        rw [Measure.bind_map (S.preserves g).aemeasurable K.aemeasurable]
        rfl
      _ = K ∘ₘ S.measure := by rw [(S.preserves g).map_eq]

/-- Each coordinate is a factor onto the original second system. -/
def independentCopiesFactor (h : IsJoining S T μ) (i : ℕ) :
    FactorMap h.independentCopiesSystem T where
  toFun w := w i
  equivariant _ := rfl
  preserves := by
    refine ⟨measurable_pi_apply i, ?_⟩
    change (independentCopies h.conditionalSecond ∘ₘ S.measure).map (fun w ↦ w i) = T.measure
    rw [Measure.map_comp _ _ (measurable_pi_apply i), ← h.conditionalSecond_barycenter]
    apply Measure.bind_congr_right
    exact ae_of_all _ fun x ↦ (Kernel.map_apply _ (measurable_pi_apply i) x).trans
      (independentCopies_map_eval h.conditionalSecond x i)

end IsJoining

end Mixing
end
end
