module

public import PCoeff.CordPrefix

/-! # The signed counts of each selected layer are in the height kernel -/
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


theorem paint_census (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (ha : ∀ i, Y i ∈ piece p.top x (F' i)) (hy : Function.Injective Y)
    (he : ∀ i, g i = φ (acc Y f (Y i)) - φ (acc Y f (Y i) - f i)) :
    census F' g = Ink.paint p (census F' f) φ := by
  funext i
  obtain ⟨A,B,ht,hi⟩ := List.eq_append_cons_of_mem (hp.2.2 i).1
  have hpref (A B : List (Fin k)) (h : p.top = A ++ B) :=
    transform_prefix (A:=A) (B:=B) (by rw [← h]; exact hp.1)
      (by rw [← h]; exact fun j ↦ (hp.2.2 j).1) hx (by rw [← h]; exact ha) hy he
      (F':=F')
  have h₁ := hpref A (i::B) ht
  have h₂ := hpref (A++[i]) B (by simp [ht])
  rw [spanLen_append,spanLen_append,
    show spanLen [i] (census F' g) = census F' g i by simp [spanLen],
    show spanLen [i] (census F' f) = census F' f i by simp [spanLen]] at h₂
  rw [Ink.paint,ht,position_at _ _ hi]
  linarith only [h₁,h₂]

theorem transformed (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (ha : ∀ i, Y i ∈ piece p.top x (F' i)) (hy : Function.Injective Y)
    (he : ∀ i, g i = φ (acc Y f (Y i)) - φ (acc Y f (Y i) - f i))
    (hk : height p (census F' f) = 0) :
    height p (census F' g) = 0 := by
  rw [paint_census hp hx ha hy he]
  exact (Ink.coat hp hk φ).1

end Thread

end Hinge

end Prism
end PMix.Fixed
