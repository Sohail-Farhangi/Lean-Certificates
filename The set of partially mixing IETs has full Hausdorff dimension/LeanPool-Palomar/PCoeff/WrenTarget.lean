module

public import PCoeff.WrenTotal

/-! # Reserve the payment at one named loser before summing the common amounts -/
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

variable {R : ℝ}

variable {S : Finset (Fin k)}

open Radial
variable {α : Type*} {F₀ : Filter α} {b₀ u₀ : α → ℝ}

open Dock Return PMix.Marker
variable {δ : ℝ} {Y₀ : ℝ → Set (Joint k)}

open Shape
variable {β : Bool} {Q : ℝ}

namespace Gate
open Sector Traverse.Twins
variable {E J : List (Arrow (Fin k))}

open Defect Peak PMix.Window
variable {π : Equiv.Perm (Fin k)} {T : Shining π} {g : ℝ}


open Peak.Channeled.Spot Peak.Channeled

variable {H : Block T.row T.L T.R 1} {f b' : Fin k → ℝ}

open Riding.Sea RankBand Traverse
variable {τ : ℝ}

variable {δ' R' : ℝ}

open Basin.Moor
variable {W : List (Fin k)}


namespace Bay
variable {D₁ : List (Fin k)}

open Harbor Flint
namespace Wren
open Gate.Deck
variable {D F K L H₀ A₀ G₀ : ℝ} {h₀ h₁ : Space k} {ρ : Side} {e' : Arrow (Fin k)}

theorem Run.target (P₀ : Run p e W x y v z) (hp : p.Valid)
    (hx : ∀ m, 0 < x m) (hy : ∀ m, 0 < y m) (hv : v ≤ z)
    (ha : z ⬝ᵥ y = v ⬝ᵥ x) (hn : n ∈ W) :
    (z n - v n - v e.winner) * |p.jump x e.winner| ≤
      v e.winner * (x e.winner - (y e.winner + y n)) := by
  obtain ⟨A,B,ht⟩ := P₀.shape
  have h₁ (m) (hm : m ∈ W.toFinset) : y m = x m :=
    P₀.widths m (by rintro rfl; exact P₀.alone (List.mem_toFinset.mp hm))
  rw [← sub_sub,mul_sub _ (_-_ ) (y n),le_sub_iff_add_le]
  rw [Helm.gap hp ht hx,spanLen,← List.sum_toFinset _ P₀.simple,Finset.mul_sum]
  have hs : v e.winner * y n =
      ∑ m ∈ W.toFinset, if m = n then v e.winner * y n else 0 := by simp [hn]
  rw [hs,← Finset.sum_add_distrib]
  calc
    _ ≤ ∑ m ∈ W.toFinset, (z m - v m)*y m := by
      apply Finset.sum_le_sum
      intro m hm
      rw [← h₁ m hm]
      by_cases hh : m = n
      · subst m; rw [ite_eq_left rfl]; exact le_of_eq (by ring)
      rw [ite_eq_right hh,add_zero]
      have h₂ := (P₀.payments m (List.mem_toFinset.mp hm)).2
      have h₃ := (P₀.payments n hn).1
      exact mul_le_mul_of_nonneg_right (by linarith only [h₂,h₃]) (hy m).le
    _ ≤ (z-v) ⬝ᵥ y := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun m _ _ ↦ mul_nonneg (sub_nonneg.mpr (hv m)) (hy m).le)
    _ = v ⬝ᵥ (x-y) := by rw [sub_dotProduct,ha,dotProduct_sub]
    _ = _ := by
      unfold dotProduct
      rw [Finset.sum_eq_single e.winner]
      · rfl
      · intro m _ hm; simp [P₀.widths m hm]
      simp

end Wren

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
