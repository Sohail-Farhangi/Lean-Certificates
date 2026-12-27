module
public import Szemeredi.ArrayState

/-! # Local samplers for the ordered diagram -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace

namespace Szemeredi.Seeds.Diagram

variable {n : ℕ} {Ω X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {K : Parents n}

abbrev Rule (K : Parents n) (X Y : Type*) :=
  ∀ i : Fin n, Summary K X Y i × unitInterval → Y

def step (f : Rule K X Y) (i : Fin n) : State n X Y × unitInterval → State n X Y :=
  write i ∘ appendSample (summary K i) (f i)

theorem measurable_step {f : Rule K X Y} (hf : ∀ i, Measurable (f i)) (i : Fin n) :
    Measurable (step f i) :=
  (measurable_write i).comp (measurable_appendSample (measurable_summary _ _) (hf i))

variable [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {a : Ω → Fin n → X} {b : Ω → Fin n → Y}

/-- The hypotheses on a distinguished finite diagram. The local
independence condition concerns only the strict lower fields. -/
structure Ordered (μ : Measure Ω) (K : Parents n) (a : Ω → Fin n → X)
    (b : Ω → Fin n → Y) : Prop where
  ma : Measurable a
  mb : Measurable b
  order : ∀ i, ∀ j ∈ K i, j.val < i.val
  exposed : ∀ i, fields a i ≤ fields b i
  nested : ∀ i, lower K b i ≤ fields b i
  hierarchy : ∀ i, RelativeTo μ (fields b i) (prior (fields b) i.val) (lower K b i)
  localProjection : ∀ i, RelativeTo μ (fields a i) (lower K b i) (lower K a i)

theorem Ordered.project (h : Ordered μ K a b) (y₀ : Y) (i : Fin n) :
    RelativeTo μ (fields b i) (observed (stage a b y₀ i.val))
      (observed (summary K i ∘ stage a b y₀ i.val)) := by
  rw [observed_stage,observed_summary K a b y₀ h.order]
  exact expose_diagram _ _ _ _ (fun _ => h.mb.eval.comap_le)
    h.exposed h.nested (lower_prior K b h.order) (lower_prior K a h.order)
    h.hierarchy h.localProjection i

variable [StandardBorelSpace Y] [Nonempty Y]

theorem Ordered.rules (h : Ordered μ K a b) (y₀ : Y) :
    ∃ f : Rule K X Y, (∀ i, Measurable (f i)) ∧
      ∀ i, MeasurePreserving (step f i) ((μ.map (stage a b y₀ i.val)).prod volume)
        (μ.map (stage a b y₀ (i.val+1))) := by
  have he : ∀ i : Fin n, ∃ g : Summary K X Y i × unitInterval → Y,
      Measurable g ∧ MeasurePreserving (write i ∘ appendSample (summary K i) g)
        ((μ.map (stage a b y₀ i.val)).prod volume) (μ.map (stage a b y₀ (i.val+1))) := by
    intro i
    have hm := measurable_stage a b y₀ h.ma h.mb i.val
    obtain ⟨g,hg,_,ht⟩ := local_sampler (y := fun w => b w i) hm
      (measurable_summary K i) h.mb.eval (h.project y₀ i)
    have hw : MeasurePreserving (write i) (μ.map (fun w => (stage a b y₀ i.val w,b w i)))
        (μ.map (stage a b y₀ (i.val+1))) := by
      refine ⟨measurable_write i,?_⟩
      rw [Measure.map_map (measurable_write i) (hm.prodMk h.mb.eval)]
      exact congrArg (fun g => μ.map g) (funext (write_stage a b y₀ i))
    exact ⟨g,hg,hw.comp ht⟩
  choose f hf hstep using he
  exact ⟨f,hf,hstep⟩

end Szemeredi.Seeds.Diagram
