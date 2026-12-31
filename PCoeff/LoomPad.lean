module

public import PCoeff.LoomThrough
public import PCoeff.LoopPositive

/-! # Positive initial loops give an outer sample of every tower -/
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


theorem pad (hr : Standard r) (h : Reach r p) (hx : ∀ i, 0 < x i) :
    ∃ M y j, Walk r M p ∧ Widths M y x ∧ (∑ i, x i) ≤ position r.top y j ∧
      ∀ l w, 0 < product ℝ (M++l) j w := by
  obtain ⟨N,hN,hn⟩ := loop_positive hr
  obtain ⟨l,hl⟩ := h
  let M := N++l
  have hm := hN.append hl
  let y := product ℝ M *ᵥ x
  have hw : Widths M y x := hm.width_iff.mpr ⟨hx,rfl⟩
  obtain ⟨hv,a,b,A,B,he,ht,hb⟩ := hr
  refine ⟨M,y,b,hm,hw,?_,fun v w ↦ ((hn b w).trans_le (entry_left N l _ _)).trans_le
    (entry_left M v _ _)⟩
  have hh : (∑ i, x i) ≤ y a := by
    change _ ≤ ∑ i, product ℝ M a i * x i
    apply Finset.sum_le_sum
    intro i _
    apply le_mul_of_one_le_left (hx i).le
    obtain ⟨n,hn'⟩ := Rank.integral M a i
    have hpos : 0 < (n:ℝ) := hn'.symm ▸ (hn a i).trans_le (entry_left N l _ _)
    rw [← hn']
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.cast_pos.mp hpos).ne'
  rw [ht,position,ite_eq_right he.symm]
  exact hh.trans (le_add_of_nonneg_right (position_nonneg _ _ hw.positive))

end Thread

end Hinge

end Prism
end PMix.Fixed
