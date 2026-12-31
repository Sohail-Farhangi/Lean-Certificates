module

public import PCoeff.LoomArea

/-! # Counting the successive returns to the closing interval -/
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


def level (P : Fin (n+1) → ℝ) (L : Fin (m+1) → ℝ) (c t : ℝ) :=
  scan L t - c*scan P t

theorem closing (h : March T L b) (hb : 0 < b) (t : ℝ) :
    scan (T ∘ L) t = scan L t + if t ∈ Ico (L 0-b) (L 0) then 1 else 0 := by
  by_cases ht : t ∈ Ico (L 0-b) (L 0)
  · rw [ite_eq_left ht,scan,scan,Fin.sum_univ_castSucc,Fin.sum_univ_succ (fun i ↦ below t (L i))]
    simp only [Function.comp_apply,h.2,h.1,below,ite_eq_left ht.1,ite_eq_right ht.2.not_ge,
      zero_add]
  rw [ite_eq_right ht,add_zero]; exact h.sum_eq hb.le t ht

theorem evolution (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (ha : ∀ i, P i ∈ piece p.top x (I i)) (hb : ∀ i, L i ∈ piece p.top x (J i))
    (hP : March (p.iet x) P d) (hL : March (p.iet x) L b) (hd : 0 < d) (ho : 0 < b)
    (hu : Vacant (p.iet x ∘ L) (P 0) d)
    (hk : height p (vector (List.ofFn J)) = c • height p (vector (List.ofFn I))) (j) :
    level P L c (p.iet x (L j)) = level P L c (L j) -
      if p.iet x (L j) ∈ Ico (L 0-b) (L 0) then 1 else 0 := by
  have h₁ := jump_scan hp hx hb (hb j)
  have h₂ := flow_scan hp hx ha (hb j) hP hd.le (hu j)
  rw [closing hL ho,hk,Pi.smul_apply,smul_eq_mul] at h₁
  unfold level
  linarith only [h₁,congrArg (c * ·) h₂]

end Thread

end Hinge

end Prism
end PMix.Fixed
