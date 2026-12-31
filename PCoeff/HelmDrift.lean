module

public import PCoeff.HelmCenter
public import PCoeff.BankPrimitive

/-! # The drift speed of a broad column is at least the comparison speed -/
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


theorem drift_lower (h : Walk p M q) (hp : p.Valid) (hw : Widths M x y)
    (hx : Normalized x) (hc : ∀ j, height p z j ≤ 1)
    (hh : ∀ j, 0 < height q (undo M z) j)
    (hs : s = p.jump x ⬝ᵥ f)
    (hl : volumeLoss p x f s < height q (undo M z) i * (y i - 3*|s|)) :
    |s| * height q (undo M z) i ≤ (height p z ⬝ᵥ f) * |q.jump y i| := by
  obtain ⟨t,hg,ha,hb⟩ := center h hp hw hx hc (hh i).le hl
  obtain ⟨U,hu,hf,he⟩ := hg.2.2
  have ht := transport_area h hp (undo M f) z
  rw [cancel h,← roof_eq (h.valid hp) he] at ht
  by_contra! hn

  have hw' : Edge.cost (height q (undo M z)) U * |q.jump y i| < |s| * height q (undo M z) i := by
    rw [Edge.cost,← ht]; exact hn
  have hi := monotone_word (h.valid hp) (h.width_iff.mp hw).1 hh hf (i:=i)
    (by linarith only [hw',mul_le_mul_of_nonneg_right ha (hh i).le])
    (by linarith only [hw',mul_lt_mul_of_pos_right hb (hh i)])
  have hm : multiple q (undo M f) i := by
    refine ⟨U.length,List.length_pos_iff.mpr hu,?_⟩
    change row q (vector U - undo M f) = 0 at he
    rw [hi,map_sub,map_smul,sub_eq_zero] at he
    exact he.symm
  obtain ⟨n,_,h₁,h₂⟩ := Bank.period h hp hw hm z
  rw [hs,h₁,h₂,abs_mul,Nat.abs_cast] at hn
  linarith only [hn]

end Helm

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
