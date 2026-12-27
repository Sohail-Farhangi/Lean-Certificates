module
public import Revision.YDLoss

/-! The loss budget leaves the same strictly positive reserve for every good base configuration. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

namespace Reduction
open Sections
open TopologicalSpace
open scoped ENNReal
open RegisterAction
variable {K : Type} [MetricSpace K] [CompactSpace K] [Group K] [IsTopologicalGroup K]
    [MeasurableSpace K] [BorelSpace K] {ν : Measure K} [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] {Z : Process} (α : Raw Z K)

theorem ample_core {A : Set (Z.Y × K)} (ha : MeasurableSet A)
    (hp : 0 < (Z.μ.prod ν) A) {F : Set Time} (hf : F.Finite) :
    ∃ B, Z.Pos B ∧ ∃ V ∈ 𝓝 (1:K), ∃ η : ℝ≥0∞, 0 < η ∧ ∀ t z, z ∈ B →
      (∀ f ∈ F, Z.R (f t) z ∈ B ∧ α.c (f t) z ∈ V) →
      η ≤ ν (Prod.mk z ⁻¹' sliceAt α A F t) := by
  let _ : Fintype (↥F) := hf.fintype
  let n := Fintype.card (Option (↥F))
  obtain ⟨O,ho,hp',hb⟩ := pick (Z:=Z) ha hp n
  obtain ⟨C,V,hc,hh,hv,he⟩ := buffer ho hp' n
  refine ⟨_,hb,V,hv,_,tsub_pos_of_lt hh,?_⟩
  intro t z hz ht

  let k : Option (↥F) → K
    | none => 1
    | some f => α.c (f.val t) z
  let D : Option (↥F) → Set K
    | none => Prod.mk z ⁻¹' A
    | some f => Prod.mk (Z.R (f.val t) z) ⁻¹' A
  apply reserve (O:=O) k D
  · intro i x hx
    cases i with
    | none => simpa [k] using hc hx
    | some f => exact he _ (ht _ f.property).2 x hx
  · intro i
    cases i with
    | none => exact hz
    | some f => exact (ht _ f.property).1
  intro x hx
  have h0 := hx none
  change (1:K)*x ∈ Prod.mk z ⁻¹' A at h0
  rw [one_mul] at h0
  exact ⟨h0,Set.mem_iInter₂.mpr fun f h => hx (some ⟨f,h⟩)⟩


end Reduction


end Katznelson.Lifting
end
