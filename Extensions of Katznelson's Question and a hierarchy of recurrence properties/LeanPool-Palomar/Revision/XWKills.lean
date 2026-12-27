module
public import Revision.XWModulus

/-! For a periodic image of any integer-vector path, simultaneous coordinate divisibility by one modulus annihilates the image. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.Phase
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MeasureTheory

variable {I H : Type} [Fintype I] [AddCommGroup H]

theorem kills {v : ℤ → I → ℤ} {φ : (I → ℤ) →+ H}
    (hc : Cycles (φ ∘ v)) :
    ∃ m : ℕ, 0 < m ∧ ∀ n, (∀ i, (m:ℤ) ∣ v n i) → φ (v n) = 0 := by
  have hs : Cycles (φ.rangeRestrict ∘ v) := by
    obtain ⟨m,hm,h⟩ := hc
    exact ⟨m,hm,fun n => Subtype.ext (h n)⟩
  obtain ⟨m,hm,hh⟩ := finite_mod hs.finite
  refine ⟨m,hm,fun n hn => ?_⟩
  choose y hy using hn
  have hv : v n = m • y := by ext i; simp [hy i]
  have hz := hh _ ⟨n,rfl⟩ (φ.rangeRestrict y)
    (by rw [← map_nsmul,← hv]; rfl)
  exact congrArg Subtype.val hz


end Katznelson.Lifting.Averaging.Phase
end
