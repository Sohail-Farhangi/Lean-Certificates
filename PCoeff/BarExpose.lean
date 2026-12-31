module

public import PCoeff.BarSquare
public import PCoeff.EdgeMissed

/-! # A definite loss for each exposed terminal label -/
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


theorem no_double (hp : p.Valid) (hs : Isolated p x w)
    (hz : ∀ m, 0 < height p z m) (hx : ∀ i, 0 < x i)
    (ha : t ∈ piece p.top x w) (he : t < position p.top x w + |s|)
    (hg : t ∈ good p x v s) : t+p.jump x w ∉ good p x v s := by
  intro hb
  obtain ⟨h₁,h₂⟩ := good_pair hg hb
  have hh := together hp hs hz hx h₁ h₂
  rcases le_total 0 s with hl|hl
  · rw [abs_of_nonneg hl] at he
    simp only [Edge.first,Edge.last,max_eq_left hl,max_eq_right (neg_nonpos.mpr hl),sub_zero] at hh
    linarith only [he,(hh.mpr ha).1]
  · rw [abs_of_nonpos hl] at he
    simp only [Edge.first,Edge.last,max_eq_right hl,max_eq_left (neg_nonneg.mpr hl),sub_zero] at hh
    linarith only [he,(hh.mp ha).1]

theorem exposed (hp : p.Valid) (hx : ∀ i, 0 < x i) (hs : Isolated p x w)
    (hz : ∀ m, 0 < height p z m) (s : ℝ) (v : Fin k → ℝ) :
    let H := (good p x v s)ᶜ
    min (x w) |s| ≤ share H (piece p.top x w) + share H (piece p.bottom x w) := by
  let I := Set.Ico (position p.top x w) (position p.top x w + min (x w) |s|)
  let H := (good p x v s)ᶜ
  let U := H ∩ piece p.top x w
  let V := H ∩ piece p.bottom x w
  let W := (fun t ↦ t + p.jump x w) ⁻¹' V
  have hw : volume W = volume V := measure_preimage_add_right volume (p.jump x w) V
  have hm : volume.real I = min (x w) |s| := by
    have hd : 0 ≤ min (x w) |s| := le_min (hx _).le (abs_nonneg _)
    unfold I
    rw [measureReal_def,Real.volume_Ico,add_sub_cancel_left,ENNReal.toReal_ofReal hd]
  have hi : I ⊆ U ∪ W := by
    intro t ht
    have hj : t ∈ piece p.top x w := Set.Ico_subset_Ico le_rfl (by gcongr; exact min_le_left _ _) ht
    by_cases hg : t ∈ good p x v s
    · refine Or.inr ⟨no_double hp hs hz hx hj (lt_of_lt_of_le ht.2
        (add_le_add_right (min_le_right _ _) _)) hg,?_⟩
      have hh := arrives hp hx hj
      rwa [hp.iet_apply hx hj] at hh
    exact Or.inl ⟨hg,hj⟩
  have h₁ : volume U ≠ ∞ := piece_finite _ _ _ _
  have h₂ : volume W ≠ ∞ := hw.trans_ne (piece_finite _ _ _ _)
  refine hm.ge.trans ((measureReal_mono hi (measure_union_lt_top h₁.lt_top h₂.lt_top).ne).trans ?_)
  refine (measureReal_union_le _ _).trans_eq ?_
  rw [measureReal_def,measureReal_def,hw]
  rfl


end Hinge

end Prism
end PMix.Fixed
