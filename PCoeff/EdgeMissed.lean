module

public import PCoeff.EdgeBreak
public import PCoeff.EdgePrice

/-! # A direct linear bound in the horizontal displacement -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Edge
open PMix.Rauzy Suspend PMix.Fixed.Clock Matrix Finset
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {x y z τ : Fin k → ℝ} {a b t : ℝ} {i j : Fin k} {G : Set ℝ}

variable {u w : List (Fin k)} {v : Fin k → ℝ}

variable {s : ℝ} {L : List (Fin k)}


theorem missed (hp : p.Valid) (hx : ∀ i, 0 < x i) (h : Break p x i j)
    (hs : ∀ i, |s| ≤ x i) (v : Fin k → ℝ) :
    let H := (good p x v s)ᶜ
    |s| ≤ share H (piece p.top x j) + share H (piece p.bottom x j) := by
  let I := Set.Ico (position p.top x j) (position p.top x j + |s|)
  let H := (good p x v s)ᶜ
  let U := H ∩ piece p.top x j
  let V := H ∩ piece p.bottom x j
  let W := (fun t ↦ t + p.jump x j) ⁻¹' V
  have hw : volume W = volume V := measure_preimage_add_right volume (p.jump x j) V
  have hm : volume.real I = |s| := by simp [I,measureReal_def,Real.volume_Ico]
  have hi : I ⊆ U ∪ W := by
    intro t ht
    have hj : t ∈ piece p.top x j := Set.Ico_subset_Ico le_rfl (by gcongr; exact hs j) ht
    by_cases hg : t ∈ good p x v s
    · refine Or.inr ⟨forbidden hp hx h (hs i) ht hj hg,?_⟩
      have hh := arrives hp hx hj
      rwa [hp.iet_apply hx hj] at hh
    exact Or.inl ⟨hg,hj⟩
  have h₁ : volume U ≠ ∞ := piece_finite _ _ _ _
  have h₂ : volume W ≠ ∞ := hw.trans_ne (piece_finite _ _ _ _)
  refine hm.ge.trans ((measureReal_mono hi (measure_union_lt_top h₁.lt_top h₂.lt_top).ne).trans ?_)
  refine (measureReal_union_le _ _).trans_eq ?_
  rw [measureReal_def,measureReal_def,hw]
  rfl

end Edge

end PMix.Fixed
