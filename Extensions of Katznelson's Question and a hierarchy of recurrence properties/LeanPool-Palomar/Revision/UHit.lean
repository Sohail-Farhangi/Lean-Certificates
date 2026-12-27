module
public import Revision.UChoice
public import Revision.UPairs

/-! The simultaneous positive base set with prescribed motion, parameter constraints and small multipliers. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace RegisterAction
open scoped Pointwise

namespace Cocycle
open Curves
variable {K : Type} [MetricSpace K] [Group K] {Z : Process}
    (α : Cocycle Z K)
variable {G D : Type} [Group G] [TopologicalSpace G] [ContinuousMul G] [Group D]
  {T : G} {φ : D →* G} (C : Corner T Z φ)
variable [CompactSpace K] [IsTopologicalGroup K]


variable {E : Type} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] [ProperSpace E] (ρ : Model K E)
include ρ

include C

theorem simultaneous {J : G} (h : Selects φ J) {U : Set G} (hu : U ∈ 𝓝 J)
    {W : Set ℤ} (hw : W ∈ around) (l : ℤ) {B : Set Z.Y} (hb : Z.Pos B)
    {F : Set Time} (hf : F.Finite) (hs : ∀ f ∈ F, IntegralCentered f)
    {V : Set K} (hv : V ∈ 𝓝 1) :
    ∃ t : ℤ, l < t ∧ t ∈ W ∧ T^t ∈ U ∧ ∃ Y, Z.Pos Y ∧
      ∀ z ∈ Y, z ∈ B ∧ ∀ f ∈ F, Z.R (f t) z ∈ B ∧ α.C (f t) z ∈ V := by
  obtain ⟨A,R,hr,ha⟩ := finite_rows hf hs
  let N := {x : Array A K | ∀ r ∈ R, x r ∈ V}
  have hn : N ∈ 𝓝 (1:Array A K) := by
    change ∀ᶠ x in 𝓝 (1:Array A K), ∀ r ∈ R, x r ∈ V
    apply (eventually_all_finite hr).mpr
    exact fun r _ => (continuous_apply r).continuousAt.preimage_mem_nhds hv

  obtain ⟨t,hl,⟨ht,ht'⟩,hu',Y,hY,h⟩ := α.small_return A C ρ h hu (inter_mem hw ha)
    l hb hr hn
  refine ⟨t,hl,ht,hu',Y,hY,fun z hz => ⟨(h z hz).1,?_⟩⟩
  intro f hf'
  obtain ⟨r,hr',he⟩ := ht' f hf'
  rw [he]
  exact ⟨(h z hz).2.1 r hr',(h z hz).2.2 r hr'⟩

end Cocycle

end RegisterAction

end Katznelson.Lifting
end
