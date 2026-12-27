module
public import Revision.AOrbits
public import Revision.AProbes

/-! Only countably many orbit tests are needed, even for arbitrary compact metrizable groups. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
variable {K W : Type} [Group K] [TopologicalSpace K] [CompactSpace K] [TopologicalSpace W]
   [T2Space W] [NormalSpace W] [SecondCountableTopology W]

theorem Move.identify (R : Move K W) {P : Plane} {V : Times} (h : Resolves V P)
    {f : P.X → W} (hf : ∀ t ∈ R.tests, Measurable (t ∘ f))
    (hr : ∀ t ∈ R.tests, Follows V P (t ∘ f)) :
    ∀ᵐ z ∂P.μ, ∃ g, R.act g (f z) = f (P.S (b 1) z) := by
  let U := fun t : R.tests => {p : W × W | t.val p.1 ≠ t.val p.2}
  have ho (t : R.tests) : IsOpen (U t) := isOpen_ne_fun
    (t.val.continuous.comp continuous_fst) (t.val.continuous.comp continuous_snd)
  obtain ⟨s,hc,hs⟩ := isOpen_iUnion_countable U ho
  have ht : ∀ᵐ z ∂P.μ, ∀ t ∈ s, t.val (f (P.S (b 1) z)) = t.val (f z) :=
    (ae_ball_iff hc).mpr fun t _ =>
      observed h (hf _ t.property) (fun _ => t.property.1 _) (hr _ t.property)
  filter_upwards [ht] with z hz
  by_contra hn
  obtain ⟨t,hmem,he⟩ := R.separate hn
  have hu : (f z,f (P.S (b 1) z)) ∈ ⋃ i, U i := Set.mem_iUnion.mpr ⟨⟨t,hmem⟩,he⟩
  rw [← hs] at hu
  obtain ⟨i,hi,hi'⟩ := Set.mem_iUnion₂.mp hu
  exact hi' (hz i hi).symm

end Katznelson.Lifting.Averaging
end
