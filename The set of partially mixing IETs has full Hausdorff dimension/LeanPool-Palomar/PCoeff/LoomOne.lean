module

public import PCoeff.LoomDye
public import PCoeff.LoomCount

/-! # One circuit is indecomposable in visit coordinates -/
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


theorem size_v (c : Fin (n+1) → Bool) (I : Fin (n+1) → Fin k) (P : Fin (n+1) → ℝ) :
    size (tint (samples I P) c) = vector (List.ofFn I) := by
  funext i
  rw [size_eq,Pi.add_apply,tint_count,tint_count,← Finset.sum_add_distrib,vector_eq]
  refine Finset.sum_congr rfl (fun j _ ↦ ?_)
  by_cases hj : I j = i <;> cases c j <;> simp [hj]

theorem turn_color (c : Fin (n+1) → Bool) (h : ∀ i, c (finRotate _ i) = c i) :
    ∀ i, c i = c 0 := by
  intro i
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih => rw [← following,h,ih]

theorem single (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (ha : ∀ i, P i ∈ piece p.top x (I i)) (hy : Function.Injective P)
    (he : ∀ i j, p.iet x (P i) ≤ p.iet x (P j) → P (finRotate _ i) ≤ P (finRotate _ j)) :
    Solid p (vector (List.ofFn I)) := by
  intro C hC hc
  have hh := size_v (fun _ ↦ true) I P
  have hl := hh.trans hC.symm
  obtain ⟨c,hd⟩ := dye (F':=I) (Y:=P) (C:=C) (fun i ↦
    Nat.cast_injective (R:=ℝ) (by simpa [size,tint] using congrFun hl i))
  have hD : tint (samples I P) c = C := funext hd
  subst C
  have ht := turn_color c ((invariant hp hx ha hy (finRotate _) he c).mp hc)
  cases hs : c 0 with
  | false =>
    left
    funext i
    rw [tint_count]
    simp [ht,hs]
  | true =>
    right
    funext i
    rw [tint_count,vector_eq]
    simp [ht,hs]

end Thread

end Hinge

end Prism
end PMix.Fixed
