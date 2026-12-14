module

public import NilBohr.AlweissAnnihilator
public import NilBohr.AlweissSpectrumBase
public import NilBohr.AlweissRank

/-! # Lifting the annihilating characters to eigenfunctions -/

@[expose] public section
noncomputable section
namespace NilBohr.Alweiss

variable {X : Type} [TopologicalSpace X] {N D : ℕ}

def rowHom (w : Fin N → ℤ) : Torus N →+ UnitAddCircle where
  toFun := fun a => rowValue a w
  map_zero' := by simp [rowValue]
  map_add' := by intro a b; simp [rowValue, smul_add, Finset.sum_add_distrib]

theorem row_eigen {T : X ≃ₜ X} {a : Torus N} (H : AddSubgroup (Torus N))
    {π : X → Torus N ⧸ H} (hπ : Continuous π)
    (he : ∀ z, π (T z) = π z + (a : Torus N ⧸ H))
    (w : Fin N → ℤ) (hw : ∀ b ∈ H, ∑ j, w j • b j = 0) :
    ∃ f, IsEigen T (rowValue a w) f := by
  have hk : H ≤ (rowHom w).ker := fun b hb => hw b hb
  let q := QuotientAddGroup.lift H (rowHom w) hk
  have hc : Continuous (rowHom w) := by
    unfold rowHom
    change Continuous fun b : Torus N => ∑ i, w i • b i
    fun_prop
  have hq : Continuous q := by
    apply (QuotientAddGroup.isQuotientMap_mk H).continuous_iff.mpr
    exact hc
  refine ⟨q ∘ π, hq.comp hπ, ?_⟩
  intro z
  rw [Function.comp_apply, he, map_add]
  rfl

theorem SpectrumBound.graph {T : X ≃ₜ X} {a : Torus N} (h : SpectrumBound T a D)
    (H : AddSubgroup (Torus N)) (hc : IsClosed (H : Set (Torus N)))
    {π : X → Torus N ⧸ H} (hπ : Continuous π)
    (he : ∀ z, π (T z) = π z + (a : Torus N ⧸ H)) :
    ∃ G : Graph D, G.free ⊆ Finset.range N ∧ N ≤ G.free.card + D ∧
      ∀ x : ℕ → ℝ, (∀ j, j ∉ G.free → x j = 0) → torusPoint N (G.point x) ∈ H := by
  obtain ⟨W, hw, hW⟩ := h
  have hs (w : Fin N → ℤ) (hb : ∀ b ∈ H, ∑ j, w j • b j = 0) :
      (fun j => (w j : ℝ)) ∈ W := by
    obtain ⟨f,hf⟩ := row_eigen H hπ he w hb
    exact hW w f hf
  obtain ⟨V, hv, hsub⟩ := subspace_from_span H hc W hw hs
  obtain ⟨G,hg,hcard,hmem⟩ := graph_in_subspace V hv
  exact ⟨G,hg,hcard,fun x hx => hsub _ (hmem x hx)⟩

end NilBohr.Alweiss
