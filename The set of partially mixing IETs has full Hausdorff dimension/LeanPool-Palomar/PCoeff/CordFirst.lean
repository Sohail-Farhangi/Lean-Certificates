module

public import PCoeff.CordLayer
public import PCoeff.CordOffset

/-! # First-drop regularity in a bracketed closing interval -/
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


theorem first_drop (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (ha : ∀ i, P i ∈ piece p.top x (I i)) (hb : ∀ i, L i ∈ piece p.top x (J i))
    (hP : March (p.iet x) P d) (hL : March (p.iet x) L b) (hd : 0 < d) (ho : 0 < b)
    (hv : Vacant P (L 0) b) (h₁ : P 0 < L 0-b) (hn : ∀ j, L j ≠ P 0-d)
    (hk : height p (vector (List.ofFn J)) = c • height p (vector (List.ofFn I))) :
    Drops L b (level P L c) (p.iet x) := by
  have hv' := out_empty hP hd hv h₁
  have hw := silence hd (flux hp hx ha hb hP hL ho.le hv' hk) hn
  apply evolution hp hx ha hb hP hL hd ho _ hk
  intro i
  change p.iet x (L i) ∉ Ico (P 0-d) (P 0)
  induction i using Fin.lastCases with
  | last => rw [hL.2]; exact fun he ↦ h₁.not_ge he.2.le
  | cast j => rw [hL.1]; exact hw _

end Thread

end Hinge

end Prism
end PMix.Fixed
