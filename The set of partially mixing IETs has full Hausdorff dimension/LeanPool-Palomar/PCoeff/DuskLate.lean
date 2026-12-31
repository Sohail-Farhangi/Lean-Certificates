module

public import PCoeff.WardRead
public import PCoeff.InkUnit
public import PCoeff.ShapeRank

/-! # Following the rightmost outside interval in a row -/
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

namespace Dusk
variable {S : Finset (Fin k)} {δ D : ℝ}

def Late (A : List (Fin k)) (x : Fin k → ℝ) (S : Finset (Fin k)) (i : Fin k) :=
  i ∉ S ∧ ∀ j, j ∉ S → tip A x j ≤ tip A x i

theorem late (A : List (Fin k)) (x : Fin k → ℝ) (hi : i ∉ S) :
    ∃ j, Late A x S j := by
  obtain ⟨j,hj,hh⟩ := Finset.exists_max_image Sᶜ (tip A x)
    ⟨i,Finset.mem_compl.mpr hi⟩
  exact ⟨j,Finset.mem_compl.mp hj,fun m hm ↦ hh m (Finset.mem_compl.mpr hm)⟩

theorem tail_bound (h : Whole A) (hx : ∀ m, 0 < x m) (hi : Late A x S i)
    (hb : 0 ≤ b) (hh : ∀ m ∈ S, x m ≤ b) :
    (∑ m, x m) - k*b ≤ tip A x i ∧ tip A x i ≤ ∑ m, x m := by
  have ht := order_pieces hx h.1
  have hu := h.1
  obtain ⟨U,V,rfl,_⟩ := List.eq_append_cons_of_mem (h.2 i)
  have hs : ∀ m ∈ V, m ∈ S := by
    rw [List.pairwise_append,List.pairwise_cons] at ht
    intro m hm
    by_contra hn
    exact ((ht.2.1.1 m hm).trans_lt (lt_add_of_pos_right _ (hx m))).not_ge (hi.2 m hn)
  have hv : spanLen V x ≤ k*b := by
    rw [spanLen,← List.sum_toFinset _ (List.nodup_cons.mp (List.nodup_append.mp hu).2.1).2]
    have he := Finset.sum_le_sum (s:=V.toFinset) (f:=x) (g:=fun _ ↦ b)
      (fun m hm ↦ hh m (hs m (List.mem_toFinset.mp hm)))
    rw [Finset.sum_const,nsmul_eq_mul] at he
    refine he.trans (mul_le_mul_of_nonneg_right ?_ hb)
    exact_mod_cast (show V.toFinset.card ≤ k by simpa using Finset.card_le_univ V.toFinset)
  rw [← spanLen_full h.1 h.2,tip,suffix_position hu,spanLen_append]
  have he := spanLen_nonneg V hx
  rw [show spanLen (i::V) x = x i + spanLen V x by simp [spanLen]]
  constructor <;> linarith

theorem last_bound (h : Whole A) (hx : ∀ m, 0 < x m)
    (hi : i ≠ j) :
    tip A (Pi.single i 1) j = 1 ↔ tip A x i ≤ tip A x j := by
  obtain ⟨U,V,rfl,_⟩ := List.eq_append_cons_of_mem (h.2 j)
  have ho := order_pieces hx h.1
  rw [List.pairwise_append,List.pairwise_cons] at ho
  rw [tip,Ink.unit_pos h.1 (h.2 i),Pi.single_eq_of_ne hi.symm,add_zero]
  by_cases hu : i ∈ U
  · exact iff_of_true (ite_eq_left hu) ((ho.2.2 i hu j List.mem_cons_self).trans
      (le_add_of_nonneg_right (hx j).le))
  have hv := (List.mem_cons.mp ((List.mem_append.mp (h.2 i)).resolve_left hu)).resolve_left hi
  exact iff_of_false (by simp [hu]) ((ho.2.1.1 i hv).trans_lt
    (lt_add_of_pos_right _ (hx i))).not_ge

end Dusk

end Strand

end Hinge

end Prism
end PMix.Fixed
