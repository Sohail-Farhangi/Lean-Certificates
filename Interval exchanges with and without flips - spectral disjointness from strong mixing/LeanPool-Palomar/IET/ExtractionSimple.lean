module

public import IET.ExtractionFiber

/-! # A nonzero twisted map between simple families is an isomorphism

Simplicity is imposed only for admissible subspace families: in the
application these are the measurable rational families. This distinction
matters since an arbitrary pointwise choice along orbits need not be
measurable. The ambient transports need not be linear over a fixed field;
the proof permits the semilinear transports induced by substitution.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set

namespace IET.Extraction

variable {K X A B : Type*} [Field K] [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] [MeasurableSpace X]
    {μ : Measure X} {S : X → X} {α : X → A → A} {β : X → B → B} {c : X → K}

/-- Simplicity relative to a specified class of subspace families. -/
def Simple (μ : Measure X) (S : X → X) (α : X → A → A)
    (ok : (X → Submodule K A) → Prop) : Prop :=
  ∀ W, ok W → (∀ᵐ x ∂μ, α x '' (W x : Set A) = (W (S x) : Set A)) →
    (∀ᵐ x ∂μ, W x = ⊥) ∨ (∀ᵐ x ∂μ, W x = ⊤)

/-- The intertwiner equation in a frame of the line of multiplier c. -/
def Twisted (μ : Measure X) (S : X → X) (α : X → A → A) (β : X → B → B)
    (c : X → K) (P : X → B →ₗ[K] A) : Prop :=
  ∀ᵐ x ∂μ, ∀ b, α x (P x b) = c x • P (S x) (β x b)

variable {P : X → B →ₗ[K] A}

theorem Twisted.ker (h : Twisted μ S α β c P)
    (hα : ∀ᵐ x ∂μ, Function.Injective (α x) ∧ α x 0 = 0)
    (hβ : ∀ᵐ x ∂μ, Function.Surjective (β x))
    (hc : ∀ᵐ x ∂μ, c x ≠ 0) :
    ∀ᵐ x ∂μ, β x '' (LinearMap.ker (P x) : Set B) = (LinearMap.ker (P (S x)) : Set B) := by
  filter_upwards [h, hα, hβ, hc] with x ht ha hb hn
  ext y
  constructor
  · rintro ⟨b, h₀, rfl⟩
    have he := ht b
    rw [show P x b = 0 from h₀, ha.2] at he
    exact (smul_eq_zero.mp he.symm).resolve_left hn
  · intro hy
    obtain ⟨b, rfl⟩ := hb y
    refine ⟨b, ?_, rfl⟩
    change P x b = 0
    apply ha.1
    rw [ht, show P (S x) (β x b) = 0 from hy, smul_zero, ha.2]

theorem Twisted.range (h : Twisted μ S α β c P)
    (hβ : ∀ᵐ x ∂μ, Function.Surjective (β x))
    (hc : ∀ᵐ x ∂μ, c x ≠ 0) :
    ∀ᵐ x ∂μ, α x '' (LinearMap.range (P x) : Set A) = (LinearMap.range (P (S x)) : Set A) := by
  filter_upwards [h, hβ, hc] with x ht hb hn
  ext y
  constructor
  · rintro ⟨_, ⟨b, rfl⟩, rfl⟩
    exact ⟨c x • β x b, (map_smul _ _ _).trans (ht b).symm⟩
  · rintro ⟨b, rfl⟩
    obtain ⟨v, hv⟩ := hb ((c x)⁻¹ • b)
    refine ⟨P x v, ⟨v, rfl⟩, ?_⟩
    rw [ht, hv, map_smul, smul_inv_smul₀ hn]

theorem Twisted.bijective [NeZero μ] (h : Twisted μ S α β c P)
    {okA : (X → Submodule K A) → Prop} {okB : (X → Submodule K B) → Prop}
    (hsA : Simple μ S α okA) (hsB : Simple μ S β okB)
    (hα : ∀ᵐ x ∂μ, Function.Injective (α x) ∧ α x 0 = 0)
    (hβ : ∀ᵐ x ∂μ, Function.Surjective (β x)) (hc : ∀ᵐ x ∂μ, c x ≠ 0)
    (hgood : okB (fun x => LinearMap.ker (P x)) ∧ okA (fun x => LinearMap.range (P x)))
    (hne : ∀ᵐ x ∂μ, P x ≠ 0) : ∀ᵐ x ∂μ, Function.Bijective (P x) := by
  rcases hsB _ hgood.1 (h.ker hα hβ hc) with hker | hbad
  · rcases hsA _ hgood.2 (h.range hβ hc) with hbad | hr
    · obtain ⟨x, hx, hx'⟩ := (hbad.and hne).exists
      exact (hx' (LinearMap.range_eq_bot.mp hx)).elim
    · filter_upwards [hker, hr] with x hx hy
      exact ⟨LinearMap.ker_eq_bot.mp hx, LinearMap.range_eq_top.mp hy⟩
  · obtain ⟨x, hx, hx'⟩ := (hbad.and hne).exists
    exact (hx' (LinearMap.ker_eq_top.mp hx)).elim

end IET.Extraction
end
