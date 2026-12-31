module

public import PCoeff.LoomFlat

/-! # Comparing points and unit-vector prefix positions -/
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


theorem before (hn : A.Nodup) (hx : ∀ i, 0 < x i) (hi : i ∈ A) (hj : j ∈ A)
    (hij : i ≠ j) (hu : a ∈ piece A x i) (hv : b ∈ piece A x j) :
    below b a = position A (Pi.single i 1) j := by
  obtain ⟨B,E,rfl,_⟩ := List.eq_append_cons_of_mem hj
  rw [Ink.unit_pos hn hi]
  have hh := order_pieces hx hn
  rw [List.pairwise_append] at hh
  by_cases h : i ∈ B
  · have ht := hu.2.le.trans ((hh.2.2 i h j List.mem_cons_self).trans hv.1)
    simp [below,ht,h]
  have he := (List.mem_cons.mp ((List.mem_append.mp hi).resolve_left h)).resolve_left hij
  have ht := hv.2.trans_le (((List.pairwise_cons.mp hh.2.1).1 i he).trans hu.1)
  simp [below,h,ht.not_ge]

theorem change (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (hu : a ∈ piece p.top x i) (hv : b ∈ piece p.top x j) :
    below (p.iet x b) (p.iet x a) - below b a = p.jump (Pi.single i 1) j := by
  by_cases h : i = j
  · subst i
    rw [hp.iet_apply hx hu,hp.iet_apply hx hv,Rows.jump]
    simp only [below,add_le_add_iff_right,sub_self]
    have hz {B : List (Fin k)} (hn : B.Nodup) (hj : j ∈ B) :
        position B (Pi.single j 1) j = 0 := by
      obtain ⟨L,R,rfl,hL⟩ := List.eq_append_cons_of_mem hj
      rw [Ink.unit_pos hn (by simp),ite_eq_right hL]
    rw [hz hp.1 (hp.2.2 j).1,hz hp.2.1 (hp.2.2 j).2,sub_self]
  rw [before hp.1 hx (hp.2.2 _).1 (hp.2.2 _).1 h hu hv,
    before hp.2.1 hx (hp.2.2 _).2 (hp.2.2 _).2 h (arrives hp hx hu) (arrives hp hx hv)]
  rfl

end Thread

end Hinge

end Prism
end PMix.Fixed
