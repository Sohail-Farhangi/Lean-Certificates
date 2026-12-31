module

public import PCoeff.ArcRight
public import PCoeff.StrandLate

/-! # A return crossing the dominant column must use only one intervening letter -/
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

namespace Strand
open Mosaic PMix.Fixed.Prism.Hinge.Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

namespace Arc


theorem hit (U : List (Fin k)) (hi : i ∈ U) : 0 < vector U i := by
  induction U with
  | nil => simp at hi
  | cons j U ih =>
    rw [cons_vector,vector_one,Pi.add_apply]
    rcases List.mem_cons.mp hi with rfl|hi
    · rw [Pi.single_eq_same]
      exact add_pos_of_pos_of_nonneg one_pos (counts_nn _ _)
    exact add_pos_of_nonneg_of_pos (by by_cases ho : i = j <;> simp [ho]) (ih hi)

theorem one (L : End p w B C) (hx : ∀ j, 0 < x j) (hd : 0 < spanLen C x)
    (hl : spanLen C x ≤ x w) (ha : position p.bottom x w ≤ a)
    (hf : follows p x (i::U) a b) (hh : ∀ j, 0 ≤ height p (vector (i::U)) j) :
    i ∈ C ∧ U = [] := by
  have ha' := arrives L.valid hx hf.1
  have hr (j) (hj : j ∈ i::U) := right L.valid hx (counts_nn _) hh (hit _ hj)
  have hw : w ∉ i::U := fun hm ↦ (neg_lt_zero.mpr hd).not_ge
    ((hr w hm).trans_eq (L.jump x))
  have hi : i ∈ C := by
    have hm := (L.valid.2.2 i).2
    rw [L.bottom,List.mem_append,List.mem_cons] at hm
    rcases hm with hi | rfl | hi
    · have ht := L.bot_tip hx hi
      have hp := ha'.2
      rw [L.valid.iet_apply hx hf.1] at hp
      exact False.elim (hp.not_ge (ht.trans (ha.trans
        (le_add_of_nonneg_right (hr i List.mem_cons_self)))))
    · exact (hw List.mem_cons_self).elim
    exact hi
  refine ⟨hi,?_⟩
  cases U with
  | nil => rfl
  | cons j U =>
    have h₁ : p.iet x a ∈ piece p.top x w := L.late hx hi hl ha'
    have h₂ : p.iet x a ∈ piece p.top x j := hf.2.1
    have he := piece_unique hx h₁ h₂ (L.valid.2.2 w).1 (L.valid.2.2 j).1
    exact (hw (by rw [he]; simp)).elim

end Arc

end Strand

end Hinge

end Prism
end PMix.Fixed
