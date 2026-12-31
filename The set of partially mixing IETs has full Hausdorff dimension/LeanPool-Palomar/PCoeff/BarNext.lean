module

public import PCoeff.BarRight

/-! # Failure at one of two successor intervals -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

variable {v : Fin k → ℝ}

theorem next_miss (hp : p.Valid) (hx : ∀ i, 0 < x i) (ht' : After p.top w i) (hb : After p.bottom w j)
    (hi : Isolated p x w) (hz : ∀ m, 0 < height p z m)
    (hs : ∀ i, |s| ≤ x i) (v : Fin k → ℝ) :
    let H := (good p x v s)ᶜ
    |s| ≤ share H (piece p.top x i) + share H (piece p.bottom x j) := by
  let I := Set.Ico (position p.top x i) (position p.top x i + |s|)
  let H := (good p x v s)ᶜ
  let U := H ∩ piece p.top x i
  let V := H ∩ piece p.bottom x j
  let W := (fun t ↦ t + p.jump x w) ⁻¹' V
  have hw : volume W = volume V := measure_preimage_add_right volume (p.jump x w) V
  have hm : volume.real I = |s| := by simp [I,measureReal_def,Real.volume_Ico]
  have hr : I ⊆ U ∪ W := by
    intro t ht
    obtain ⟨h₁,h₂,h₃,h₄⟩ := right_edge ht' hb (hs _) (hs _) (hs _) ht
    by_cases hg : t ∈ good p x v s
    · exact Or.inr ⟨no_right hp hi hz hx h₃ h₄ hg,h₂⟩
    exact Or.inl ⟨hg,h₁⟩
  have h₁ : volume U ≠ ∞ := piece_finite _ _ _ _
  have h₂ : volume W ≠ ∞ := hw.trans_ne (piece_finite _ _ _ _)
  refine hm.ge.trans ((measureReal_mono hr (measure_union_lt_top h₁.lt_top h₂.lt_top).ne).trans ?_)
  refine (measureReal_union_le _ _).trans_eq ?_
  rw [measureReal_def,measureReal_def,hw]
  rfl


end Hinge

end Prism
end PMix.Fixed
