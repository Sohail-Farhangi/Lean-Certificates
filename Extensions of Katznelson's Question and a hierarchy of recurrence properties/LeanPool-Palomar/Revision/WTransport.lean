module
public import Revision.WProduct
public import Revision.RSectionAE

/-! Transport from one generic section to its translate in the law stabilizer. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

namespace Generic.Right
variable {X K : Type} [TopologicalSpace X] [Group K] [MetricSpace K]
    {T : System X} [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [MetrizableSpace X]
    (s : Right T K) {μ : ProbabilityMeasure X}

omit [CompactSpace X] [MetrizableSpace X] in
theorem typical.translate (h : T.InvariantLaw μ) {x : X} (hx : typical T μ x)
    (j : ℤ) : typical T μ (T j x) := by
  have he : μ.map (T j) = μ := ProbabilityMeasure.toMeasure_injective
    (by rw [ProbabilityMeasure.toMeasure_map,(h j).map_eq])
  have ht := ((ProbabilityMeasure.continuous_map (T.cont j)).tendsto μ).comp hx
  have hc (i : ℤ) (u : X) : T j (T i u) = T i (T j u) := by
    rw [← T.add,← T.add,add_comm]
  rw [he] at ht
  exact ht.congr (push T (T.cont j) hc x)

variable [CompactSpace K]
theorem transport [MeasurableSpace (s.stabilizer μ)] [BorelSpace (s.stabilizer μ)]
    {Z : Process} {b : Z.Y → X} (hb : Measurable b)
    (ht : ∀ᵐ y ∂Z.μ, typical T μ (b y)) (h : T.InvariantLaw μ)
    (j : ℤ) (hr : ∀ᵐ y ∂Z.μ, ∃ k, s.act k (b (Z.R j y)) = T j (b y)) :
    ∃ c : Z.Y → s.stabilizer μ, Measurable c ∧
      ∀ᵐ y ∂Z.μ, s.act (c y) (b (Z.R j y)) = T j (b y) := by
  have : Nonempty X := ⟨b ht.exists.choose⟩
  let : CompactSpace (s.stabilizer μ) := isCompact_iff_compactSpace.mp
    (s.closed μ).isCompact
  let f : X × (s.stabilizer μ) → X × X := fun p => (p.1,s.act p.2 p.1)
  have hf : Continuous f := continuous_fst.prodMk (s.cont.comp
    ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst))
  let g := fun y => (b (Z.R j y),T j (b y))
  have hg : Measurable g := (hb.comp (Z.mp j).measurable).prodMk ((T.cont j).measurable.comp hb)
  have ha : ∀ᵐ y ∂Z.μ, g y ∈ Set.range f := by
    filter_upwards [ht,(Z.mp j).quasiMeasurePreserving.ae ht,hr] with y hy hy' hh
    obtain ⟨k,hk⟩ := s.connect hy' (typical.translate h hy j) hh
    exact ⟨(b (Z.R j y),k),Prod.ext rfl hk⟩
  obtain ⟨u,hu,he⟩ := Reduction.lift_ae hf hg ha
  refine ⟨fun y => (u y).2,measurable_snd.comp hu,?_⟩
  filter_upwards [he] with y hy
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj hy
  rw [← h₁]
  exact h₂

end Generic.Right

end Katznelson.Lifting
end
