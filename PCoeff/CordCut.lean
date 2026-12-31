module

public import PCoeff.CordLayer
public import PCoeff.CordTake

/-! # An antitone level selects the initial return word -/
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


theorem cut_at (J : Fin (m+1) → Fin k) (f : Fin (m+1) → ℝ) (hf : Antitone f) :
    ∃ r : ℕ, 0 < r ∧ census J (fun j ↦ stripe (f 0) (f j)) = vector ((List.ofFn J).take r) := by
  let E := Finset.univ.filter (fun j ↦ f 0 ≤ f j)
  have hE : E.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_rfl⟩⟩
  obtain ⟨i,hi,hm⟩ := Finset.exists_max_image E Fin.val hE
  refine ⟨i.val+1,Nat.succ_pos _,?_⟩
  rw [← cut_count]
  apply congrArg (census J)
  funext j
  have he : f 0 ≤ f j ↔ j.val < i.val+1 :=
    ⟨fun h ↦ Nat.lt_succ_iff.mpr (hm j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)),
      fun h ↦ (Finset.mem_filter.mp hi).2.trans (hf (show j ≤ i from Nat.lt_succ_iff.mp h))⟩
  simp only [stripe,he]

end Thread

end Hinge

end Prism
end PMix.Fixed
