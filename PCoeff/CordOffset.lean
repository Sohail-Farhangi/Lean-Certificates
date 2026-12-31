module

public import PCoeff.CordUnique

/-! # Offsets for two distinct closing lengths -/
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

variable {X : Fin k → ℝ} {M N : List (Arrow (Fin k))}

variable {f g : α → ℝ} {φ : ℝ → ℝ} {D' : Finset α} {u : ℝ}

variable {B' : Fin (m+1) → ℝ} {δ : ℝ}


theorem longer_choice (hg : Gap P a) (L : Fin (m+1) → ℝ) (d : ℝ)
    (hb : 0 < b) (hl : 2*b < a) :
    ∃ s ∈ Ioo 0 (a-b), Free (translate P s) L d ∧ Vacant (translate P s) (L 0) b := by
  let K : Fin ((m+1)+(m+1)) → ℝ := Fin.append L (fun i ↦ L i+d)
  obtain ⟨s,hs,hF,hV⟩ := choice hg K hb hl
  have h₁ : K 0 = L 0 := by
    exact (Fin.append_left L (fun i ↦ L i+d) (0 : Fin (m+1)))
  rw [h₁] at hV
  refine ⟨s,hs,⟨?_,?_⟩,hV⟩
  · intro i j
    simpa [K] using hF.1 i (Fin.castAdd (m+1) j)
  intro j hj
  apply hF.1 0 (Fin.natAdd (m+1) j)
  unfold K
  rw [Fin.append_right,hj,sub_add_cancel]

end Thread

end Hinge

end Prism
end PMix.Fixed
