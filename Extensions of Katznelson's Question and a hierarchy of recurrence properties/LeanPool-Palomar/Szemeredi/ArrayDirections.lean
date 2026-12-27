module
public import Szemeredi.ArrayExpand
public import Szemeredi.ArrayOrdering

/-! # Hierarchy and local projection at every subset of directions -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace

namespace Szemeredi.Seeds.Array

variable {d k : ℕ} {B : Set ℕ} {x y : Cell d} {Ω : Type*} {A F : Bits d Ω}
  {I J : Finset (Fin d)}

theorem expand_parent (e : I ≃ Fin k) (π : ℕ → Pad d B) (hπ : Function.Surjective π)
    (hx : ∀ i, x i ∉ B) :
    parent (A ∘ expand e π) B (takeCell e x) = strict A B x I := by
  apply le_antisymm
  · apply generateFrom_le
    rintro _ ⟨b,⟨hb,j,hj⟩,rfl⟩
    let i := e.symm j
    have hi : (expand e π b).1 i.val ≠ x i.val := by
      rw [expand_on e π _ _ i.prop, show e i = j from e.apply_symm_apply _]
      exact hj
    apply (le_iSup (fun r : I => scope A B x (I.erase r.val)) i)
    change MeasurableSet[scope A B x (I.erase i.val)] (A (expand e π b))
    apply bit_meas
    have h : expand e π b ∈ block B x I := expand_allowed e π hπ ▸ mem_image_of_mem _ hb
    intro r
    exact (h r).imp_right fun p =>
      ⟨Finset.mem_erase.mpr ⟨fun he => hi (he ▸ p.2), p.1⟩,p.2⟩
  · refine iSup_le fun i => generateFrom_le ?_
    rintro _ ⟨a,ha,rfl⟩
    have h : a ∈ block B x I := block_mono (Finset.erase_subset _ _) ha
    rw [← expand_allowed e π hπ] at h
    obtain ⟨b,hb,rfl⟩ := h
    have hB : (expand e π b).1 i.val ∈ B := (ha i.val).resolve_right
      fun q => Finset.notMem_erase _ _ q.1
    rw [expand_on e π _ _ i.prop] at hB
    exact bit_meas (A ∘ expand e π)
      ⟨hb,e i,by rw [takeCell_on e _ i.prop]; exact ne_of_mem_of_not_mem hB (hx _)⟩

variable [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem split_scope (hB : B.Infinite) (hB' : Bᶜ.Infinite) (hx : ∀ i, x i ∉ B)
    (hA : ∀ a, MeasurableSet (A a)) (hF : ∀ a, MeasurableSet (F a))
    (hj : Joint μ A F) (hsub : strict A B x I ≤ strict F B x I) :
    RelativeTo μ (scope A B x I) (strict F B x I) (strict A B x I) := by
  have : Nonempty B := hB.nonempty.to_subtype
  obtain ⟨π,hπ⟩ := exists_surjective_nat (Pad d B)
  let e := Fintype.equivFin I
  rw [← expand_node e π hπ, ← expand_parent e π hπ hx, ← expand_parent e π hπ hx]
  apply split_labels hB hB' (fun j => hx (e.symm j).val)
    (fun a => hA _) (fun a => hF _) (hj.expand e π)
  rw [← expand_parent e π hπ hx, ← expand_parent e π hπ hx] at hsub
  exact hsub

end Szemeredi.Seeds.Array
