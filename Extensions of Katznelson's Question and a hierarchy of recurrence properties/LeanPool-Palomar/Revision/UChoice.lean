module
public import Revision.USelect

/-! Equation (16.8) and simultaneous attainment of small normalized configurations. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace RegisterAction
open scoped Pointwise
namespace Cocycle
open Stability Curves
variable {K : Type} [MetricSpace K] [Group K] {Z : Process}
  (α : Cocycle Z K) (A : Register)
variable {G D : Type} [Group G] [TopologicalSpace G] [ContinuousMul G] [Group D]
  {T : G} {φ : D →* G} (C : Corner T Z φ)
variable [CompactSpace K] [IsTopologicalGroup K]


variable {E : Type} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] [ProperSpace E] (ρ : Model K E)
include ρ

theorem equation16_8 {J : G} (h : Selects φ J) {U : Set G} (hu : U ∈ 𝓝 J)
    {V : Set (Array A K)} (hv : V ∈ 𝓝 1) :
    ∃ x : C.Point, φ x.label ∈ U ∧ ∃ y ∈ V, y ∈ α.Attain A x.p := by
  let H := α.graph A C ρ
  let π : H →* D := C.π.comp ((MonoidHom.fst _ _).comp H.subtype)
  let ψ : H →* Array A K := (MonoidHom.snd _ _).comp H.subtype
  have hp : Surjective π := by
    intro d
    obtain ⟨x,hx⟩ := C.cover d
    obtain ⟨y,hy⟩ := α.layer_live A C x
    exact ⟨⟨(x,y),hy⟩,hx⟩
  obtain ⟨g,hg,hk⟩ := h π hp ψ U hu V hv
  exact ⟨g.val.1,hg,g.val.2,hk,α.layer_le A C _ g.property⟩

include C in
theorem small_return {J : G} (h : Selects φ J) {U : Set G} (hu : U ∈ 𝓝 J)
    {W : Set ℤ} (hw : W ∈ around) (l : ℤ) {B : Set Z.Y} (hb : Z.Pos B)
    {F : Set A.Row} (hf : F.Finite) {V : Set (Array A K)} (hv : V ∈ 𝓝 1) :
    ∃ t : ℤ, l < t ∧ t ∈ W ∧ T^t ∈ U ∧ α.Result A B F t V := by
  obtain ⟨U',hu',ho,he⟩ := mem_nhds_iff.mp hu
  have h0 : normalize A (1:Array A K) = 1 := by ext1; simp [normalize]
  have hh : normalize A ⁻¹' interior V ∈ 𝓝 (1 : Array A K) :=
    (normalize_cont A).continuousAt.preimage_mem_nhds (by rw [h0]; exact interior_mem_nhds.mpr hv)
  obtain ⟨x,hx,y,hy,hk⟩ := α.equation16_8 A C ρ h (ho.mem_nhds he) hh
  have hl : ∀ᶠ t in baseF x.p, l < t := x.live.1 l
  have ht := x.live.2.2.1.eventually (eventually_mem_set.mpr (ho.mem_nhds hx))
  have hs := hk B hb F hf V (mem_interior_iff_mem_nhds.mp hy)
  obtain ⟨t,h1,h2,h3,h4⟩ := (hl.and (((eventually_mem_set.mpr hw).filter_mono
    (C.filter_le x)).and (ht.and hs))).exists
  exact ⟨t,h1,h2,hu' h3,h4⟩
end Cocycle

end RegisterAction

end Katznelson.Lifting
end
