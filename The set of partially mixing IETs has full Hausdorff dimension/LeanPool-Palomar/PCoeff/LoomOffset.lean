module

public import PCoeff.LoomMeet

/-! # Choosing a disjoint translate of a wide reference tower -/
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


def translate (P : Fin (n+1) → ℝ) (s : ℝ) := fun i ↦ P i + s

def Free (P : Fin (n+1) → ℝ) (L : Fin (m+1) → ℝ) (d : ℝ) : Prop :=
  (∀ i j, P i ≠ L j) ∧ (∀ j, L j ≠ P 0-d)

theorem twin_offsets (P : Fin (n+1) → ℝ) (L : Fin (m+1) → ℝ) (hl : 2*d < a) :
    ∃ s ∈ Ioo 0 (a-2*d), Free (translate P s) L d ∧ Free (translate P (s+d)) L d := by
  let Z := Fin (n+1) × Fin (m+1) × Fin 3
  let F : Z → ℝ := fun u ↦ L u.2.1 - P u.1 + (u.2.2.val:ℝ)*d - d
  have hn : (Ioo 0 (a-2*d)).Infinite := Set.Ioo_infinite (by linarith)
  obtain ⟨s,hs,hf⟩ := hn.exists_notMem_finite (Set.finite_range F)
  refine ⟨s,hs,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro i j he
    apply hf; refine ⟨(i,j,1),?_⟩
    change L j - P i + ((1:Fin 3).val:ℝ)*d - d = s
    unfold translate at he; norm_num; linarith only [he]
  · intro j he
    apply hf; refine ⟨(0,j,2),?_⟩
    change L j - P 0 + ((2:Fin 3).val:ℝ)*d - d = s
    unfold translate at he; norm_num; linarith only [he]
  · intro i j he
    apply hf; refine ⟨(i,j,0),?_⟩
    change L j - P i + ((0:Fin 3).val:ℝ)*d - d = s
    unfold translate at he; norm_num; linarith only [he]
  intro j he
  apply hf; refine ⟨(0,j,1),?_⟩
  change L j - P 0 + ((1:Fin 3).val:ℝ)*d - d = s
  unfold translate at he; norm_num; linarith only [he]

end Thread

end Hinge

end Prism
end PMix.Fixed
