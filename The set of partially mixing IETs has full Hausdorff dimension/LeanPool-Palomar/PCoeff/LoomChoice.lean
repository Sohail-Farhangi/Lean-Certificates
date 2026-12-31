module

public import PCoeff.LoomOffset

/-! # At least one of the translates leaves the closing interval empty -/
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

namespace Thread
variable {e : Arrow (Fin k)} {C D : Fin k → List Bool} {y : Fin k → ℝ} {σ : Side}

open Rank
variable {α : Type} [Fintype α] {Y Z : α → ℝ} {F' : α → Fin k} {K : Fin k → List α} {m n : ℕ}

variable {P : Fin (n+1) → ℝ} {L : Fin (m+1) → ℝ} {I : Fin (n+1) → Fin k} {J : Fin (m+1) → Fin k}

variable {T : ℝ → ℝ}


theorem choice (hg : Gap P a) (L : Fin (m+1) → ℝ) (hd : 0 < d) (hl : 2*d < a) :
    ∃ s ∈ Ioo 0 (a-d), Free (translate P s) L d ∧ Vacant (translate P s) (L 0) d := by
  obtain ⟨s,⟨hs,h₁⟩,hf,hf'⟩ := twin_offsets P L hl
  by_cases hv : Vacant (translate P s) (L 0) d
  · exact ⟨s,⟨hs,by linarith only [hd,h₁]⟩,hf,hv⟩
  unfold Vacant at hv
  push Not at hv
  obtain ⟨i,hi⟩ := hv
  refine ⟨s+d,⟨by linarith only [hd,hs],by linarith only [h₁]⟩,hf',?_⟩
  intro j hj
  simp only [translate,Set.mem_Ico] at hi hj
  by_cases he : i = j
  · subst j; linarith only [hi.1,hj.2]
  rcases le_abs.mp (hg _ _ he) with h|h <;> linarith only [h,hi.1,hi.2,hj.1,hj.2,hl,hd]

theorem move_gap (hg : Gap P a) (s : ℝ) : Gap (translate P s) a := by
  intro i j hij
  simpa only [translate,add_sub_add_right_eq_sub] using hg i j hij

end Thread

end Hinge

end Prism
end PMix.Fixed
