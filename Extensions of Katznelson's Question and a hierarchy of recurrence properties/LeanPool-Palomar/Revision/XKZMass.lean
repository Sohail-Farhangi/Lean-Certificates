module
public import Revision.XKZSpace
public import Revision.XKZWindows

/-! Long orbit segments in the independent-set shift. -/
@[expose] public section
noncomputable section
namespace Katznelson.Correspondence.Kriz
open Finset
open Filter Topology Function
open TopologicalSpace

open MeasureTheory Paper
open scoped BoundedContinuousFunction
variable {ε : ℝ} {A : ℕ → Stage ε}

theorem segment_mass (hm : Monotone (fun k => (A k).D)) (m : ℕ) :
    ∃ x : space (distSet A), (1-ε)/2 ≤
      ∫ y, read (distSet A) y ∂((act (distSet A)).orbitLaw (point x) m : Measure _) := by
  classical
  let R := distSet A
  let s : Finset ℤ := (Finset.range (m+1)).image Nat.cast
  obtain ⟨F,hf,hg,hi⟩ := windows hm s
  let x := vertex R F hi
  refine ⟨x,?_⟩
  have h (i : ℕ) : read R (act R i x) = if (i:ℤ) ∈ F then (1:ℝ) else 0 := by
    have he : act R i x ∈ event R ↔ (i:ℤ) ∈ F := by
      change word (↑F) (0+i) = true ↔ _
      simp [word]
    change (event R).indicator (fun _ => (1:ℝ)) (act R i x) = _
    simp only [Set.indicator,he]
  let g := (Finset.range (m+1)).filter fun i : ℕ => (i:ℤ) ∈ F
  have hh : g.image Nat.cast = F := by
    ext a
    simp only [g,mem_image,mem_filter]
    constructor
    · rintro ⟨i,⟨_,hi'⟩,rfl⟩
      exact hi'
    · intro ha
      obtain ⟨i,hi',rfl⟩ := mem_image.mp (hf ha)
      exact ⟨i,⟨hi',ha⟩,rfl⟩
  have inj : Injective (Nat.cast : ℕ → ℤ) := Nat.cast_injective
  have hgf : g.card = F.card := by rw [← hh, card_image_of_injective _ inj]
  rw [show s.card = m+1 by unfold s; rw [card_image_of_injective _ inj,card_range]] at hg
  change _ ≤ ∫ y, read R y ∂((act R).orbitLaw (point x) m : Measure _)
  rw [empirical_value]
  simp_rw [h]
  rw [sum_boole,hgf,le_inv_mul_iff₀ (by positivity)]
  push_cast at *
  linarith

end Katznelson.Correspondence.Kriz
end
