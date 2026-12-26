module

public import IET.ExtractionMeasurableFrame

/-! # Measurable lifts of a varying subquotient to the ambient space -/

@[expose] public section
noncomputable section
namespace IET.Extraction

open Filter MeasureTheory Module

variable {X K A B C : Type*} [MeasurableSpace X] [Field K] [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] [AddCommGroup C] [Module K C]

/-- Ambient representatives and quotient coordinates on a flag U ≤ V. -/
structure Presentation (U V : Submodule K A) (L : B →ₗ[K] A) (D : A →ₗ[K] B) : Prop where
  le : U ≤ V
  lift : ∀ v, L v ∈ V
  sectionMap : ∀ v, D (L v) = v
  ker : ∀ v ∈ V, D v = 0 ↔ v ∈ U

theorem Presentation.modulo {U V : Submodule K A} {L : B →ₗ[K] A} {D : A →ₗ[K] B}
    (p : Presentation U V L D) (v : A) (hv : v ∈ V) : v - L (D v) ∈ U := by
  apply (p.ker _ (V.sub_mem hv (p.lift _))).mp
  rw [map_sub,p.sectionMap,sub_self]

namespace Regular

variable {J : Regular X K} {u v : X → K} {a b : X → A}
  {f g : X → A →ₗ[K] B} {l : X → B →ₗ[K] C}

variable [FiniteDimensional K A] {U V : X → Submodule K A} {μ : Measure X}

/-- Choose the sections and separating maps simultaneously. Only the rank
of the difference is required to be essentially constant. -/
theorem Good.quotient (hU : J.Good U) (hV : J.Good V) (hle : U ≤ᵐ[μ] V)
    (n : ℕ) (hr : ∀ᵐ x ∂μ, finrank K (V x) = finrank K (U x) + n) :
    ∃ (L : X → (Fin n → K) →ₗ[K] A) (D : X → A →ₗ[K] (Fin n → K)),
      J.Hom L ∧ J.Hom D ∧ ∀ᵐ x ∂μ, Presentation (U x) (V x) (L x) (D x) := by
  obtain ⟨p,hp,h⟩ := hU
  let W (x : X) := V x ⊓ LinearMap.ker (p x)
  have hw : J.Good W := hV.inf hp.ker
  obtain ⟨L,hL,h₁⟩ := hw.frame n
  obtain ⟨R,hR,h₂⟩ := hL.solve
  refine ⟨_,_,hL,hR.comp ((J.fixed LinearMap.id).sub hp),?_⟩
  filter_upwards [hle,hr] with x hx hk
  have hs := splits_of_retraction hx (p x) (fun a _ => (h x).map_mem a) (h x).map_id
  have hdim : finrank K (W x) = n := by
    have hi := Submodule.finrank_sup_add_finrank_inf_eq (U x) (W x)
    rw [hs.1, hs.2.eq_bot, finrank_bot,add_zero,hk] at hi
    exact (Nat.add_left_cancel hi).symm
  obtain ⟨hi,he⟩ := h₁ x hdim
  have hmem (v) : L x v ∈ W x := he ▸ LinearMap.mem_range_self _ _
  refine ⟨hx,fun v => (hmem v).1, ?_,?_⟩
  · intro v
    change R x (L x v - p x (L x v)) = v
    rw [LinearMap.mem_ker.mp (hmem v).2,sub_zero]
    exact hi (h₂ x v)
  · intro v hv
    change R x (v - p x v) = 0 ↔ v ∈ U x
    refine ⟨fun hz => ?_, fun hu => by rw [(h x).map_id _ hu,sub_self,map_zero]⟩
    have hm : v - p x v ∈ W x := by
      refine ⟨(V x).sub_mem hv (hx ((h x).map_mem _)), ?_⟩
      change p x (v - p x v) = 0
      rw [map_sub,(h x).map_id _ ((h x).map_mem _),sub_self]
    rw [← he] at hm
    obtain ⟨w,hw⟩ := hm
    have hh := h₂ x w
    rw [hw,hz,map_zero] at hh
    exact (h x).mem_iff_map_id.mpr (sub_eq_zero.mp hh.symm).symm

end Regular
end IET.Extraction
end
