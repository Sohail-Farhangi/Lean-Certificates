module

public import PCoeff.HelmSingle

/-! # Obtaining a comparison word a prescribed distance from the column edges -/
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
namespace Helm
variable {E₀ : ℝ}


open Absolute.Frame
variable {n₀ N₀ : ℕ}


theorem center (h : Walk p M q) (hp : p.Valid) (hw : Widths M x y)
    (hx : Normalized x) (hc : ∀ j, height p z j ≤ 1)
    (hh : 0 ≤ height q (undo M z) i)
    (hl : volumeLoss p x f s < height q (undo M z) i * (y i - 3*|s|)) :
    ∃ t ∈ good q y (undo M f) s, position q.top y i + |s| ≤ Edge.first s t ∧
      Edge.first s t + |s| < position q.top y i + y i := by
  let G := Ico (position q.top y i + 2*|s|) (position q.top y i + y i - |s|)
  have he : G ⊆ inset q.top y i s := by
    intro t ht
    unfold G at ht
    rw [inset,mem_Ico]
    constructor <;> linarith only [ht.1,ht.2,abs_nonneg s]
  have hn : ¬ G ⊆ (good q y (undo M f) s)ᶜ := by
    intro hn
    have hv := Bank.floor_charge h hp hw hx hc (he.trans inset_piece)
      (fun _ ht ↦ in_inset.mp (he ht)) hn
    rw [show volume.real G = max (y i-3*|s|) 0 by
      unfold G
      rw [Real.volume_real_Ico]
      congr 1
      ring] at hv
    exact hl.not_ge ((mul_le_mul_of_nonneg_left (le_max_left _ _) hh).trans hv)
  obtain ⟨t,ht,hg⟩ := Set.not_subset.mp hn
  refine ⟨t,not_not.mp hg,?_,?_⟩
  · unfold Edge.first
    linarith only [ht.1, max_le (le_abs_self s) (abs_nonneg s)]
  exact lt_sub_iff_add_lt.mp ((first_le _ _).trans_lt ht.2)

end Helm

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
