module
public import Szemeredi.MomentsConvergence
public import Szemeredi.GraphFreeze
public import Szemeredi.GraphSupply

@[expose] public section
noncomputable section
open MeasureTheory Filter Set MeasurableSpace TopologicalSpace
open scoped Topology Classical
namespace Szemeredi.Moments.Listing
open Szemeredi.Graph (Test Cell Face)


/-! ## Clopen tests for a product of Borel codes -/

variable {I Ω Y Z : Type} [MeasurableSpace Ω] [TopologicalSpace Ω] [BorelSpace Ω]
  [TopologicalSpace Y] [TopologicalSpace Z]
  {μ : I → ProbabilityMeasure Ω} {f : Ω → Y} {g : Ω → Z}

def Visible (μ : I → ProbabilityMeasure Ω) (f : Ω → Y) : Prop :=
  ∀ C : Set Y, IsClopen C → Szemeredi.Graph.Test μ (f ⁻¹' C)

theorem visible_of_basis [CompactSpace Y] {T : Set (Set Y)}
    (ht : IsTopologicalBasis T) (h : ∀ C ∈ T, Szemeredi.Graph.Test μ (f ⁻¹' C)) :
    Visible μ f := by
  intro C hc
  have hp : ∀ y : C, ∃ U ∈ T, y.val ∈ U ∧ U ⊆ C :=
    fun y => ht.exists_subset_of_mem_open y.prop hc.isOpen
  choose U hu hv hw using hp
  obtain ⟨F,hF⟩ := hc.isClosed.isCompact.elim_finite_subcover U (fun y => ht.isOpen (hu y))
    (fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,hv _⟩)
  have he : C = ⋃ y ∈ F, U y := subset_antisymm hF (iUnion₂_subset fun y _ => hw y)
  rw [he]
  simp only [preimage_iUnion]
  exact Test.biUnion F fun i _ => h _ (hu i)

theorem Visible.prod [CompactSpace Y] [CompactSpace Z]
    [ZeroDimensionalSpace Y] [ZeroDimensionalSpace Z]
    (hf : Visible μ f) (hg : Visible μ g) : Visible μ (fun z => (f z,g z)) := by
  apply visible_of_basis (isTopologicalBasis_isClopen.prod isTopologicalBasis_isClopen)
  rintro _ ⟨A,ha,B,hb,rfl⟩
  exact (hf _ ha).inter (hg _ hb)

theorem Visible.pi {J : Type} [CompactSpace Y] [ZeroDimensionalSpace Y]
    {p : Ω → J → Y} (hp : ∀ j, Visible μ (fun z => p z j)) : Visible μ p := by
  apply visible_of_basis (isTopologicalBasis_pi fun _ => isTopologicalBasis_isClopen)
  rintro _ ⟨D,F,hD,rfl⟩
  have he : p ⁻¹' (F : Set J).pi D = ⋂ j ∈ F, (fun z => p z j) ⁻¹' D j := by
    ext z
    simp [Set.pi]
  rw [he]
  exact Test.biInter F (fun i hi => hp i (D i) (hD i hi))

theorem visible_continuous (μ : I → ProbabilityMeasure Ω) (hf : Continuous f) :
    Visible μ f := fun _ h => Test.clopen _ (h.preimage hf)

variable [MeasurableSpace Y] [BorelSpace Y] [MetrizableSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Z] [BorelSpace Z] {ρ : ProbabilityMeasure Y}

theorem visible_marginal (hf : Continuous f)
    (hp : ∀ s, MeasurePreserving f (μ s : Measure Ω) (ρ : Measure Y))
    {k : Y → Z} (hk : Measurable k) : Visible μ (k ∘ f) :=
  fun _ h => Test.marginal hf hp (hk h.isClosed.measurableSet)

end Szemeredi.Moments.Listing
