module

public import PCoeff.EdgeConserve

/-! # Interior contributions of successful pairs -/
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

def inset (L : List (Fin k)) (x : Fin k → ℝ) (i : Fin k) (s : ℝ) :=
  Set.Ico (position L x i + |s|) (position L x i + x i)

theorem inset_piece : inset L x i s ⊆ piece L x i :=
  Set.Ico_subset_Ico (le_add_of_nonneg_right (abs_nonneg _)) le_rfl

theorem in_inset :
    t ∈ inset L x i s ↔ first s t ∈ piece L x i ∧ last s t ∈ piece L x i := by
  unfold inset first last piece
  rcases le_total 0 s with hs | hs
  · rw [abs_of_nonneg hs,max_eq_left hs,max_eq_right (neg_nonpos.mpr hs),sub_zero]
    simp only [Set.mem_Ico]
    constructor
    · intro h; exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,h.2⟩⟩
    rintro ⟨ha,hb⟩; exact ⟨by linarith,hb.2⟩
  rw [abs_of_nonpos hs,max_eq_right hs,max_eq_left (neg_nonneg.mpr hs),sub_zero]
  simp only [Set.mem_Ico]
  constructor
  · intro h; exact ⟨⟨by linarith,h.2⟩,⟨by linarith,by linarith⟩⟩
  rintro ⟨ha,hb⟩; exact ⟨by linarith,ha.2⟩

theorem inset_translate (p : Rows (Fin k)) (x : Fin k → ℝ) (i : Fin k) :
    t ∈ inset p.top x i s ↔ t + p.jump x i ∈ inset p.bottom x i s := by
  simp only [inset,Rows.jump,Set.mem_Ico]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem internal_share (hp : p.Valid) (hx : ∀ i, 0 < x i) (i : Fin k) :
    share (good p x v s) (inset p.top x i s) =
      share (good p x v s) (inset p.bottom x i s) := by
  have he : good p x v s ∩ inset p.top x i s =
      (fun t ↦ t + p.jump x i) ⁻¹' (good p x v s ∩ inset p.bottom x i s) := by
    ext t
    rw [Set.mem_inter_iff,Set.mem_preimage,Set.mem_inter_iff,← inset_translate]
    exact and_congr_left fun ht ↦ good_top hp hx (in_inset.mp ht).1 (in_inset.mp ht).2 rfl
  rw [share,he,measureReal_def,measure_preimage_add_right]
  rfl

end Edge

end PMix.Fixed
