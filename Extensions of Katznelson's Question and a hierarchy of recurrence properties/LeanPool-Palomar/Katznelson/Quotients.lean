module
public import Katznelson.Reflect

@[expose] public section
noncomputable section
namespace Katznelson.Flag
open Function Multiplicative NilBohr NilBohr.NilSystems.Components

variable {G K : Type} [Group G] [Group K] {H : Subgroup G} {J : Subgroup K}

def cosets (f : G → K) (hf : ∀ x y, x⁻¹*y ∈ H → (f x)⁻¹ * f y ∈ J) : G ⧸ H → K ⧸ J :=
  Quotient.map' f fun x y h => QuotientGroup.leftRel_apply.mpr (hf x y
    (QuotientGroup.leftRel_apply.mp h))

theorem cosets_mk (f : G → K) (hf : ∀ x y, x⁻¹*y ∈ H → (f x)⁻¹ * f y ∈ J) (x : G) :
    cosets f hf (x : G ⧸ H) = (f x : K ⧸ J) := rfl

variable [TopologicalSpace G] [TopologicalSpace K]

theorem cosets_cont (f : G → K) (hf : ∀ x y, x⁻¹*y ∈ H → (f x)⁻¹ * f y ∈ J) (hc : Continuous f) :
    Continuous (cosets f hf) :=
  (QuotientGroup.isQuotientMap_mk H).continuous_iff.mpr
    (QuotientGroup.continuous_mk.comp hc)

theorem compact_factor (Λ : Subgroup G) [CompactSpace (G ⧸ Λ)] (hl : Λ ≤ H) :
    CompactSpace (G ⧸ H) := by
  have he : Surjective (cosets (id : G → G) (H := Λ) (J := H) fun _ _ h => hl h) := by
    intro z
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective z
    exact ⟨x,rfl⟩
  exact he.compactSpace (cosets_cont _ _ continuous_id)

variable [IsTopologicalGroup G] {I : Type} {A : I → G →* G}

theorem affine_exists [CompactSpace (G ⧸ H)] [T2Space (G ⧸ H)]
    (h : Dies A) (i : I) (hc : Continuous (A i)) (hA : ∀ x ∈ H, A i x ∈ H) (u : G) :
    ∃ T : (G ⧸ H) ≃ₜ (G ⧸ H), ∀ x : G, T x = (↑(u * A i x) : G ⧸ H) := by
  let f (x : G) := u * A i x
  have hq (x y : G) : (f x)⁻¹ * f y = A i (x⁻¹ * y) := by simp [f,mul_assoc]
  have hr (x y : G) (hh : x⁻¹*y ∈ H) : (f x)⁻¹ * f y ∈ H := hq x y ▸ hA _ hh
  have hb : Bijective (cosets f hr) := by
    constructor
    · intro x y
      obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨b,rfl⟩ := QuotientGroup.mk_surjective y
      rw [cosets_mk,cosets_mk,QuotientGroup.eq,QuotientGroup.eq,hq]
      exact h.reflect i H hA
    intro y
    obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨b,hb⟩ := h.onto i (u⁻¹*a)
    exact ⟨b,by rw [cosets_mk]; simp [f,hb]⟩
  let e := Equiv.ofBijective _ hb
  have hcont : Continuous e := cosets_cont f hr (continuous_const.mul hc)
  exact ⟨hcont.homeoOfEquivCompactToT2,fun x => rfl⟩

end Katznelson.Flag
end
