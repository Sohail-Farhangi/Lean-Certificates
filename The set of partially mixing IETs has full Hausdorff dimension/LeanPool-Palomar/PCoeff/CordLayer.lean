module

public import PCoeff.CordBracket
public import PCoeff.CordUnique
public import PCoeff.CordWeight
public import PCoeff.CordPaint

/-! # Selecting the upper layer of signed path counts -/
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


def stripe (δ v : ℝ) : ℝ := if δ ≤ v then 1 else 0

theorem layer (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (ha : ∀ i, P i ∈ piece p.top x (I i)) (hb : ∀ i, L i ∈ piece p.top x (J i))
    (hy : Function.Injective (Sum.elim P L))
    (hk : height p (vector (List.ofFn J)) = c • height p (vector (List.ofFn I)))
    (he : ∀ i, scan L (P i) = c*scan P (P i) + s) (h₁ : s < δ) (h₂ : δ ≤ s+c)
    (hm : ∀ j, level P L c (L j) ≤ δ) :
    height p (census J (fun j ↦ stripe δ (level P L c (L j))) - vector (List.ofFn I)) = 0 := by
  rw [← masked_count]
  refine transformed hp hx (Y:=Sum.elim P L) (f:=weights n m c) (φ:=stripe δ) (by rintro (i|j); exact ha i; exact hb j) hy ?_ ?_
  · intro i
    rw [weights_acc]
    cases i with
    | inl i =>
      have hi : level P L c (P i) = s := by rw [level,he]; ring
      simp [masked,weights,hi,stripe,h₁.not_ge,h₂]
    | inr j =>
      have hh := (sub_lt_self _ one_pos).trans_le (hm j)
      simp [masked,weights,stripe,hh.not_ge]
      congr 1
  · rw [weights_count]
    change row p (_ - _) = _
    rw [map_sub,map_smul]
    exact sub_eq_zero.mpr hk


end Thread

end Hinge

end Prism
end PMix.Fixed
