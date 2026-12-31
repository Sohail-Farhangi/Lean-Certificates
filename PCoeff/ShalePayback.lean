module

public import PCoeff.ShaleChoice

/-! # A quantitative lower bound on the width paid by repeated returns -/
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

open Basin.Moor.Loch.Point Riding.Sea.Shoal
namespace Bay
variable {D₁ : List (Fin k)}

open Harbor Flint
namespace Cliff
variable {E₀ : ℝ}


theorem payback (ha : 0 ≤ a) (hd : 0 < d) (hg : 0 ≤ g) (hR : 1 ≤ R)
    (ht : t*d ≤ R) (hi : 1 ≤ R*(a*d)) (hl : (k+1)*E₀ ≤ a*d)
    (hW : g ≤ 2*d) (hw : 5*d ≤ b)
    (h : a*(b-d-g) ≤ t*g + (k+1)*E₀) :
    d ≤ R*R*g := by
  have hv := mul_le_mul_of_nonneg_left (show 2*d ≤ b-d-g by linarith only [hw,hW]) ha
  have he : a*d ≤ t*g := by linarith only [hv,hl,h]
  have he' := mul_le_mul_of_nonneg_left he (zero_le_one.trans hR)
  calc
    _ ≤ R*(t*g)*d := le_mul_of_one_le_left hd.le (hi.trans he')
    _ = R*(t*d)*g := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht
      (zero_le_one.trans hR)) hg

theorem no_shrink (hn : W.Nodup) (hW : W ≠ []) (hy : ∀ m, 0 < y m)
    (hl : d ≤ R*R*spanLen W y) :
    ∃ j ∈ W, d ≤ k*(R*R)*y j := by
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image W.toFinset y (by simpa using hW)
  have he : spanLen W y ≤ k*y j := by
    rw [spanLen,← List.sum_toFinset _ hn]
    exact (Finset.sum_le_card_nsmul _ _ _ hmax).trans (by
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast
        (show W.toFinset.card ≤ k by simpa using Finset.card_le_univ W.toFinset)) (hy _).le)
  exact ⟨j,List.mem_toFinset.mp hj,hl.trans ((mul_le_mul_of_nonneg_left he
    (mul_self_nonneg R)).trans_eq (by ring))⟩

end Cliff

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
