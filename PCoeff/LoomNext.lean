module

public import PCoeff.LoomScan

/-! # A closing interval lies between consecutive reference visits -/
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


def Adjacent (P : Fin (n+1) → ℝ) (i j : Fin (n+1)) :=
  P i < P j ∧ ∀ u, P i < P u → P u ≤ P j → u = j

theorem bracket (hf : Function.Injective P) (hv : Vacant P t b)
    (h₁ : ∃ i, P i < t-b) (h₂ : ∃ j, t ≤ P j) (hb : 0 < b) :
    ∃ i j, Adjacent P i j ∧ P i < t-b ∧ t ≤ P j := by
  obtain ⟨i,hi⟩ := h₁
  obtain ⟨j,hj⟩ := h₂
  obtain ⟨u,hu,hu'⟩ := Finset.exists_max_image (Finset.univ.filter (fun l ↦ P l < t-b)) P
    ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  obtain ⟨v,hv₀,hv'⟩ := Finset.exists_min_image (Finset.univ.filter (fun l ↦ t ≤ P l)) P
    ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  have hu₀ := (Finset.mem_filter.mp hu).2
  have hv₁ := (Finset.mem_filter.mp hv₀).2
  refine ⟨u,v,⟨by linarith only [hu₀,hv₁,hb],?_⟩,hu₀,hv₁⟩
  intro l hl ht
  apply hf
  apply le_antisymm ht
  refine hv' l (Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩)
  by_contra! hn
  exact hl.not_ge (hu' l (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    lt_of_not_ge fun hg ↦ hv l ⟨hg,hn⟩⟩))

theorem section_count {i j : Fin (n+1)} (h : Adjacent P i j) :
    scan P (P j) - scan P (P i) = 1 := by
  rw [scan,scan,← Finset.sum_sub_distrib,Finset.sum_eq_single j]
  · simp [below,h.1.not_ge]
  · intro u _ hu
    by_cases ht : P u ≤ P i
    · simp [below,ht,ht.trans h.1.le]
    have ht' : ¬P u ≤ P j := fun e ↦ hu (h.2 u (lt_of_not_ge ht) e)
    simp [below,ht,ht']
  simp

end Thread

end Hinge

end Prism
end PMix.Fixed
