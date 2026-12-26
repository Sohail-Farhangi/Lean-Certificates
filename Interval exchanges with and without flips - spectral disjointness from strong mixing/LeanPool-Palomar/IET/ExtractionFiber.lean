module

public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Dynamics.Ergodic.Ergodic

/-! # Extracting a twisted homomorphism: the algebra in one fibre

A line quotient is specified in a frame by a nonzero linear functional
on the numerator. We may extend it to the ambient space. On passing to the
first nontrivial graded piece, its kernel contains the kernel of the graded
projection on the restricted numerator.
-/

@[expose] public section

noncomputable section

namespace IET.Extraction

variable {K M E : Type*} [Field K] [AddCommGroup M] [Module K M]
    [AddCommGroup E] [Module K E]

/-- A flag with a specified complement of its lower term in the upper. -/
def Splits (U W L : Submodule K E) : Prop := U ⊔ L = W ∧ Disjoint U L

/-- Retractions need only satisfy their retraction laws on the upper term. -/
theorem splits_of_retraction {U W : Submodule K E} (h : U ≤ W) (R : E →ₗ[K] E)
    (hR : ∀ x ∈ W, R x ∈ U) (hid : ∀ x ∈ U, R x = x) :
    Splits U W (W ⊓ LinearMap.ker R) := by
  constructor
  · apply le_antisymm (sup_le h inf_le_left)
    intro x hx
    refine Submodule.mem_sup.mpr ⟨R x, hR x hx, x - R x,
      ⟨W.sub_mem hx (h (hR x hx)), ?_⟩, add_sub_cancel _ _⟩
    change R (x - R x) = 0
    rw [map_sub, hid _ (hR x hx), sub_self]
  · refine disjoint_iff.mpr (eq_bot_iff.mpr ?_)
    intro x hx
    change x = 0
    exact (hid x hx.1).symm.trans hx.2.2

/-- On the restricted numerator V, the functional is nonzero but kills
the kernel of the projection into the chosen graded piece. -/
def Detects (V : Submodule K M) (ℓ : M →ₗ[K] K) (π : M →ₗ[K] E) : Prop :=
  (∃ v ∈ V, ℓ v ≠ 0) ∧ ∀ v ∈ V, π v = 0 → ℓ v = 0

/-- The lower term of the induced flag in the chosen piece. -/
def Lower (V : Submodule K M) (ℓ : M →ₗ[K] K) (π : M →ₗ[K] E) : Submodule K E :=
  (V ⊓ LinearMap.ker ℓ).map π

/-- In the chosen complement, exhibit the representative of the unit
of the line frame. -/
def Normal (V : Submodule K M) (ℓ : M →ₗ[K] K) (π : M →ₗ[K] E)
    (L : Submodule K E) (z : E) : Prop :=
  z ∈ L ∧ ∃ v ∈ V, ℓ v = 1 ∧ π v = z

variable {V : Submodule K M} {ℓ : M →ₗ[K] K} {π : M →ₗ[K] E} {L : Submodule K E}

theorem Detects.exists_normal (h : Detects V ℓ π)
    (hs : Splits (Lower V ℓ π) (V.map π) L) : ∃ z, Normal V ℓ π L z := by
  obtain ⟨v, hv, hne⟩ := h.1
  let w := (ℓ v)⁻¹ • v
  have hw : w ∈ V := V.smul_mem _ hv
  have hl : ℓ w = 1 := by unfold w; rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hne]
  have hm : π w ∈ Lower V ℓ π ⊔ L := hs.1.symm ▸ Submodule.mem_map.mpr ⟨w, hw, rfl⟩
  obtain ⟨a, ha, z, hz, he⟩ := Submodule.mem_sup.mp hm
  obtain ⟨t, ⟨ht, ht'⟩, rfl⟩ := Submodule.mem_map.mp ha
  refine ⟨z, hz, w-t, V.sub_mem hw ht, ?_, ?_⟩
  · rw [map_sub, hl, LinearMap.mem_ker.mp ht', sub_zero]
  · rw [map_sub, ← he, add_sub_cancel_left]

theorem Normal.ne_zero {z : E} (hz : Normal V ℓ π L z) (hd : Detects V ℓ π) : z ≠ 0 := by
  obtain ⟨_, v, hv, hl, rfl⟩ := hz
  exact fun h => one_ne_zero (hl.symm.trans (hd.2 v hv h))

theorem Normal.unique {z z' : E} (hz : Normal V ℓ π L z) (hz' : Normal V ℓ π L z')
    (hs : Splits (Lower V ℓ π) (V.map π) L) : z = z' := by
  obtain ⟨h₁, v, hv, hvl, rfl⟩ := hz
  obtain ⟨h₂, w, hw, hwl, rfl⟩ := hz'
  have ha : π v - π w ∈ Lower V ℓ π ⊓ L := by
    refine ⟨Submodule.mem_map.mpr ⟨v-w, ⟨V.sub_mem hv hw, ?_⟩, map_sub _ _ _⟩,
      L.sub_mem h₁ h₂⟩
    change ℓ (v-w) = 0
    rw [map_sub, hvl, hwl, sub_self]
  rw [disjoint_iff.mp hs.2] at ha
  exact sub_eq_zero.mp ha

end IET.Extraction
end
