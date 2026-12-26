module

public import IET.SplitMatrix
public import IET.ExtractionMeasurableRight
public import IET.ExtractionMeasurableRule

/-! # Invariant rational affine splitting between simple factors

The trace test holds almost everywhere by simplicity.  The resulting
infinitesimal fixed point need not have been chosen measurably: it only
certifies the existence of a point to which rational selection applies.
The selected section is measurable and is compatible with all changes of
frames, in particular with the specified motion over the base map.
-/

@[expose] public section
noncomputable section
namespace IET.Split

open Filter MeasureTheory Module IET.Extraction

variable {X K : Type*} [MeasurableSpace X] [Field K] [CharZero K]

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

set_option maxHeartbeats 600000 in
theorem section_rule (μ : Measure X) (S : X → X) (J : Regular X K)
    (s : X → K ≃+* K) [IsProbabilityMeasure μ] (hj : J.Glues) :
    SectionRule μ S J s := by
  intro m n hm hn α β ha hb c hc W hw p hp ht
  let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hclean := clean_block J s α β ha hb c hc W hw p hp ht
  let e : ((Fin n → K) →ₗ[K] (Fin m → K)) ≃ₗ[K] Matrix (Fin m) (Fin n) K :=
    LinearMap.toMatrix'
  let V x := (W x).map e.toLinearMap
  let q x := e (p x)
  have hv : J.Good V := hw.map (J.fixed e.toLinearMap)
  have hq : J.Vec q := hp.vec.map e.toLinearMap
  obtain ⟨w,hr,he⟩ := Frames.matrix_selection hj hv hq
  let P x := e.symm (w x)
  have heq (x) : e (P x) = w x := e.apply_symm_apply _
  have hm' (x) (f) : e f - q x ∈ V x ↔ f - p x ∈ W x := by
    change e f - e (p x) ∈ (W x).map e.toLinearMap ↔ _
    rw [← map_sub]
    constructor
    · rintro ⟨u,hu,hu'⟩
      exact (e.injective hu') ▸ hu
    · intro hf
      exact ⟨_,hf,rfl⟩
  refine ⟨P,Regular.of_vec (hr.map e.symm.toLinearMap),?_,?_⟩
  · filter_upwards [ht,hc,hclean] with x hx hc' hcl
    obtain ⟨v,hm,hv'⟩ := fixed_matrix (W x) (p x) hcl
    obtain ⟨U,B,hU,hB,hh⟩ := right_matrices (α x) (β x) hc'
    apply (hh (P x) (P (S x))).mpr
    change U * (e (P x)).map (s x) * B⁻¹ = e (P (S x))
    rw [heq,heq]
    apply (he x v hm hv').2 (S x) (s x) U B hU hB
    intro z
    obtain ⟨f,rfl⟩ := e.surjective z
    obtain ⟨g,hg⟩ := e.surjective (U * (e f).map (s x) * B⁻¹)
    rw [← hg,hm',hm']
    exact hx f g ((hh f g).mpr hg.symm)
  · filter_upwards [hclean] with x hcl
    obtain ⟨v,hm,hv'⟩ := fixed_matrix (W x) (p x) hcl
    rw [← hm',heq]
    exact (he x v hm hv').1

end IET.Split
end
