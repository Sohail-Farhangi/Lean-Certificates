module

public import PCoeff.WardFan

/-! # Testing all proper partial sums between a pair of marks -/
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

namespace Wheel
variable {P Q J : List (Fin k)}

def Lifted (J : List (Fin k)) (z : Fin k → ℝ) :=
  ∀ P Q, J = P ++ Q → P ≠ [] → Q ≠ [] → 0 < spanLen P z

theorem Lifted.change (h : Lifted J z) (he : ∀ o ∈ J, z o = v o) :
    Lifted J v := by
  rintro P Q rfl hp hq
  rw [← spanLen_congr (x:=z) (y:=v) (a:=P) (fun j hj ↦ he j (List.mem_append_left _ hj))]
  exact h _ _ rfl hp hq

def Orbit (q : Rows (Fin k)) (z : Fin k → ℝ) (i w : Fin k) : Prop :=
  ∃ A B P Q, q.top = A ++ i::(Q ++ w::P) ∧ q.bottom = B ++ [w,i] ∧
    Lifted (P++Q) z ∧ (P ≠ [] → spanLen P z ≤ ∑ j, z j)

theorem distinct (hn : (A ++ i::(Q ++ w::P)).Nodup) {o : Fin k} (h : o ∈ P++Q) :
    o ≠ i ∧ o ≠ w := by
  obtain ⟨hi,hu⟩ := List.nodup_cons.mp (List.nodup_append.mp hn).2.1
  have hw := (List.nodup_cons.mp (List.nodup_append.mp hu).2.1).1
  have hw' : w ∉ Q := fun h ↦ hu.disjoint h List.mem_cons_self
  exact ⟨fun ho ↦ hi (by subst o; simp at h ⊢; tauto),fun ho ↦ by subst o; simp [hw,hw'] at h⟩

theorem gain_sum (e : Arrow (Fin k)) (z : Fin k → ℝ) :
    ∑ m, (e.matrix ℝ *ᵥ z) m = (∑ m, z m) + z e.loser := by
  have hh (m : Fin k) :
      (e.matrix ℝ *ᵥ z) m = z m + if m = e.winner then z e.loser else 0 := by
    split
    · subst m
      rw [Arrow.mul_winner]
    next hm => rw [Arrow.mul_other _ _ hm,add_zero]
  simp [hh,Finset.sum_add_distrib]

end Wheel

end Strand

end Hinge

end Prism
end PMix.Fixed
