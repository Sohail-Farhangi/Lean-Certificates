module
public import Revision.UCocycle

/-! Sample measurability and positive base success at any finite window of rows. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace RegisterAction
open scoped Pointwise
namespace Cocycle
variable {K : Type} [TopologicalSpace K] [Group K] {Z : Process}
  (α : Cocycle Z K) (A : Register)

theorem sample_meas [SecondCountableTopology K] (t : ℤ)
    (U : Set (Array A K)) (ho : IsOpen U) :
    MeasurableSet (α.sample A t ⁻¹' U) := by
  let _ : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  have hh : Measurable (α.sample A t) := Measurable.of_eval fun a =>
    measurable_of_isOpen (α.meas (A.time a t))
  exact hh ho.measurableSet

theorem row_positive {G : Type} [Group G] [TopologicalSpace G] {T d : G} {p : Ultra}
    (hp : p ∈ Fiber T Z d) {B : Set Z.Y} (hb : Z.Pos B) {F : Set A.Row} (hf : F.Finite) :
    ∀ᶠ t in baseF p, ∃ E, Z.Pos E ∧ ∀ z ∈ E, z ∈ B ∧ ∀ a ∈ F, Z.R (A.time a t) z ∈ B := by
  let r : Ask Z := ⟨B,hb,A.time '' F,hf.image _,by
    rintro _ ⟨a,_,rfl⟩; exact A.centered a⟩
  filter_upwards [hp.2.2.2 r] with t ht
  refine ⟨_,ht,fun z hz => ?_⟩
  exact ⟨(Z.mem.mp hz).1,fun a ha => (Z.mem.mp hz).2 _ (Set.mem_image_of_mem A.time ha)⟩

end Cocycle

end RegisterAction

end Katznelson.Lifting
end
