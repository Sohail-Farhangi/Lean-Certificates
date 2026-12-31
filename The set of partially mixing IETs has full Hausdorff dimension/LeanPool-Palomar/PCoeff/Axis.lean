module

public import PCoeff.FirstDescent
public import PCoeff.EdgeLinear

/-! # The distinction between a marked rotation and an interior cut -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Order
open PMix.Rauzy
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {l : List (Arrow (Fin k))} {x : Fin k → ℝ} {u : ℝ} {a b i : Fin k}
  {A B V W : List (Fin k)}

open Matrix Finset
open scoped Matrix
variable {j : Fin k} {v : List (Arrow (Fin k))}

open PMix.Fixed.Edge Suspend


def Axis (p : Rows (Fin k)) (a b : Fin k) (A B : List (Fin k)) :=
  p.Valid ∧ a ≠ b ∧ p.top = a :: (A++[b]) ∧ p.bottom = b :: (B++[a])

def Flat (p : Rows (Fin k)) := ∃ a b A, Axis p a b A A

def Bent (p : Rows (Fin k)) :=
  ∃ i j, p.top.head? ≠ some j ∧ p.bottom.head? ≠ some j ∧
    ∀ x : Fin k → ℝ, (∀ i, 0 < x i) → Break p x i j

theorem Axis.mid (h : Axis p a b A B) (hi : i ∈ A) : i ≠ a ∧ i ≠ b := by
  have hn := h.1.1
  rw [h.2.2.1] at hn
  obtain ⟨ha,hm⟩ := List.nodup_cons.mp hn
  exact ⟨fun e ↦ ha (List.mem_append_left _ (e ▸ hi)),
    fun e ↦ hm.disjoint hi (by simp [e])⟩

theorem Axis.mem (h : Axis p a b A B) (hi : i ≠ a) (hi' : i ≠ b) :
    i ∈ A ∧ i ∈ B := by
  obtain ⟨ht,hb⟩ := h.1.2.2 i
  rw [h.2.2.1] at ht
  rw [h.2.2.2] at hb
  simp [hi,hi'] at ht hb
  exact ⟨ht,hb⟩

theorem Axis.perm (h : Axis p a b A B) : A.Perm B := by
  have hn := h.1.1
  have hm := h.1.2.1
  rw [h.2.2.1] at hn
  rw [h.2.2.2] at hm
  refine (List.perm_ext_iff_of_nodup
    (List.nodup_append'.mp (List.nodup_cons.mp hn).2).1
    (List.nodup_append'.mp (List.nodup_cons.mp hm).2).1).mpr fun i ↦ ?_
  refine ⟨fun hi ↦ (h.mem (h.mid hi).1 (h.mid hi).2).2,fun hi ↦ ?_⟩
  obtain ⟨ha,hb⟩ := List.nodup_cons.mp hm
  exact (h.mem (fun e ↦ hb.disjoint hi (by simp [e]))
    (fun e ↦ ha (List.mem_append_left _ (e ▸ hi)))).1

end Order

end PMix.Fixed
