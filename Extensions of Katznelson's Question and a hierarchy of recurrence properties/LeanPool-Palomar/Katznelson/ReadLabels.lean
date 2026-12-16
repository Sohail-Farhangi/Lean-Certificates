module
public import Katznelson.ReadClosed
public import Katznelson.ReadFactor

/-! Relating a profile selected by the finite tests to its eventual value on the extension. -/
@[expose] public section
noncomputable section
namespace Katznelson.Reading
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ENNReal

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] [MetrizableSpace X] {P : Lens X}
    {T : System X} {D : Archive} {L : ℕ → ℕ} {S : Set Profile} {W : Reader P T D L}

def Addressed (W : Reader P T D L) (γ : ℕ → ℝ≥0∞) (p : Profile) (μ : ProbabilityMeasure X) :=
  T.InvariantLaw μ ∧ ∀ i, (p,μ) ∈ track (W.b i) (γ i)

structure Labels (W : Reader P T D L) (S : Set Profile) where
  γ : ℕ → ℝ≥0∞
  decay : Tendsto γ atTop (𝓝 0)
  cont : ∀ i, Continuous (W.b i)
  uniform : ∀ μ, T.InvariantLaw μ → W.Uniform μ
  assigned : ∀ μ, T.ErgodicLaw μ → ∃ p ∈ S, Addressed W γ p μ
  unique : ∀ p ∈ S, ∀ μ ν, Addressed W γ p μ → Addressed W γ p ν → μ = ν

namespace Labels
variable (H : Labels W S)

omit [BorelSpace X] [CompactSpace X] [MetrizableSpace X] in
theorem follows {μ : ProbabilityMeasure X} {p : Profile} (h : Addressed W H.γ p μ) :
    W.Follows μ p :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds H.decay
    (fun _ => zero_le) (fun i => h.2 i)

theorem assigned_forced (rule : P.Rule D T) (hr : D.Repeats)
    {μ : ProbabilityMeasure X} {p : Profile} (he : T.ErgodicLaw μ) (h : Carries D T L p μ) :
    Addressed W H.γ p μ := by
  obtain ⟨q,_,hq⟩ := H.assigned μ he
  have := W.identify (H.uniform _ he.1) (H.follows hq) h hr rule
  exact this.symm ▸ hq

theorem continuous_laws {f : S → ProbabilityMeasure X}
    (h : ∀ x, Addressed W H.γ x.val (f x)) : Continuous f := by
  apply continuous_iff_isClosed_graph.mpr
  have eq : Function.graph f =
      {x : S × ProbabilityMeasure X | T.InvariantLaw x.2} ∩
      ⋂ i, (fun x : S × ProbabilityMeasure X => (x.1.val,x.2)) ⁻¹' track (W.b i) (H.γ i) := by
    ext ⟨x,μ⟩
    change (f x = μ) ↔ _
    constructor
    · rintro rfl
      exact ⟨(h x).1,mem_iInter.mpr (h x).2⟩
    rintro ⟨hμ,h'⟩
    exact H.unique _ x.property _ _ (h x) ⟨hμ,fun i => mem_iInter.mp h' i⟩
  rw [eq]
  exact (T.law_closed.preimage continuous_snd).inter (isClosed_iInter fun i =>
    (track_closed (H.cont i) _).preimage ((continuous_subtype_val.comp
      continuous_fst).prodMk continuous_snd))


variable {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [CompactSpace Y] [MetrizableSpace Y] {U : System Y}

include H in
theorem transport (rule : P.Rule D T) (hr : D.Repeats)
    (hc : IsClosed S) (π : Factor T U) (hm : U.Minimal)
    (h0 : 0 ∉ D.forbidden) (hne : ¬ U.Recurrent D.forbidden)
    (f : S → ProbabilityMeasure X) (hf : ∀ x, T.ErgodicLaw (f x))
    (hf' : ∀ x, Carries D T L x.val (f x)) : Nonempty (S ≃ₜ U.Boundary) := by
  have hl (x : S) := H.assigned_forced rule hr (hf x) (hf' x)
  have cont := H.continuous_laws hl
  let g : S → U.Boundary := fun x => ⟨(f x).map π.f,π.ergodic (hf x)⟩
  have cg : Continuous g := ((ProbabilityMeasure.continuous_map π.cont).comp cont).subtype_mk _
  have inj : Function.Injective g := by
    intro x y he
    have h : (f x).map π.f = (f y).map π.f := congrArg Subtype.val he
    have hx := carries_map π (hf' x)
    rw [h] at hx
    exact Subtype.ext (profile_unique hm hne h0 hr hx (carries_map π (hf' y)))
  have sur : Function.Surjective g := by
    intro ν
    obtain ⟨μ,he,hq⟩ := π.lift_ergodic (ν:=ν.val) ν.property
    obtain ⟨p,hp,e⟩ := H.assigned μ he
    let x : S := ⟨p,hp⟩
    have hx : f x = μ := H.unique _ hp _ _ (hl x) e
    exact ⟨x,Subtype.ext (by change (f x).map π.f = ν.val; rwa [hx])⟩
  let : CompactSpace S := isCompact_iff_compactSpace.mp hc.isCompact
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f:=Equiv.ofBijective g ⟨inj,sur⟩) cg⟩

end Labels

end Katznelson.Reading
end
