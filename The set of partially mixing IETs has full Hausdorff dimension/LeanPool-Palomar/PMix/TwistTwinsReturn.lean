module

public import PMix.TwistTwins
public import PMix.TwistCluster

/-! # Two samples follow the same sequence of changes of coordinates -/
@[expose] public section
noncomputable section
namespace PMix.Twist
open MeasureTheory Filter Set PMix.Components PMix.Sectors
open scoped Topology
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {m : Measure X} {ν : Measure (X × X)} {T : Motion X}


open ProbabilityTheory PMix.Observation
open scoped ProbabilityTheory
variable {R : X → X} {κ : Kernel X Y} [IsMarkovKernel κ]


variable {S : X → Y → Y}

def chain (R : X → X) (S : X → Y → Y) (x : X) (y : Y) : ℕ → Y
  | 0 => y
  | j+1 => S (R^[j] x) (chain R S x y j)

omit [MeasurableSpace X] [MeasurableSpace Y] in
theorem twins_iterate (j : ℕ) (x : X) (y z : Y) :
    (twins R S)^[j] (x,y,z) =
      (R^[j] x,chain R S x y j,chain R S x z j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply']
    rfl

variable {Z : Type*} [MeasurableSpace Z] [TopologicalSpace Z] [SecondCountableTopology Z]
  [OpensMeasurableSpace Z]

theorem twins_return [IsFiniteMeasure m]
    (h : MeasurePreserving R m m) (hs : Measurable (Function.uncurry S))
    (hk : ∀ x, MeasurePreserving (S x) (κ x) (κ (R x)))
    {f : Y × Y → Z} (hf : Measurable f)
    {E : ℕ → Set (X × Z)} (he : ∀ i, MeasurableSet (E i)) :
    ∀ᵐ x ∂m, ∀ᵐ y ∂κ x, ∀ᵐ z ∂κ x,
      MapClusterPt (f (y,z)) atTop (fun j ↦ f (chain R S x y j,chain R S x z j)) ∧
      ∀ i, (x,f (y,z)) ∈ E i →
        ∃ᶠ j in atTop, (R^[j] x,f (chain R S x y j,chain R S x z j)) ∈ E i := by
  have hu := twins_preserving h hs hk
  have hm : Measurable (fun p : X × Y × Y ↦ f p.2) := hf.comp measurable_snd
  have hv i := visit hu ((he i).preimage (measurable_fst.prodMk hm))
  have ht := ae_twins ((visit_cluster hu hm).and (ae_all_iff.mpr hv))
  filter_upwards [ht] with x hx
  filter_upwards [hx] with y hy
  filter_upwards [hy] with z hz
  simpa only [twins_iterate,mem_preimage] using hz

end PMix.Twist
