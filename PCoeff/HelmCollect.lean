module

public import PCoeff.HelmSingle
public import PCoeff.HelmTimes
public import PCoeff.HelmAdmit

/-! # Turning the short opposing suffix into an irregular return at an enlarged tolerance -/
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


def Charged (T : Shining π) (a R u : ℝ) :=
  Gently T.toChanneled (costAt R*u) ∧
    ∀ s t : ℝ, |s| * t < a → Peak.Channeled.Spot.bill T.toChanneled s t (costAt R*u) <
      (1/2)*(Speed.length T.L)⁻¹

theorem collect (hk : 4 ≤ k) (hs : Peak.Symmetric T) (hr : Solitary T.row)
    (hc : Charged T a R u) (hx : x ∈ slice T.R) (he : Entrance T (widthMap H x) z)
    (hf : Wins H u x z f) (h : Walk T.row M q) (hw : Widths M (widthMap H x) y)
    (hi : Terminal q.top i ∨ Terminal q.bottom i) (hn : ¬ Signed q (undo M f))
    (hd : d = |T.row.jump (widthMap H x) ⬝ᵥ f|) (hp : 0 < d) (hd' : 2*d ≤ T.eps)
    (ht : 0 ≤ height T.row z ⬝ᵥ f) (ht' : (height T.row z ⬝ᵥ f)*d ≤ R)
    (hR : 0 < R) (hh : 1 ≤ R * (height q (undo M z) i*d))
    (hl : missed T.row (widthMap H x) f < height q (undo M z) i * (y i-d))
    (hg : |q.jump y i| < 2*d) (hg' : d ≤ R*R*|q.jump y i|)
    (hy : 3*d ≤ y i) (ha : 0 < a) (ha' : 2*d ≤ a*y i) :
    (widthMap H x,z) ∈ rare T (floorAt R) (costAt R) u := by

  obtain ⟨hb,hN,hf'⟩ := times hR hp hh ht' hg hg'
  have hwin := single_win he hf h hw hi hn hd hp (by linarith only [hd',hp]) ht hl
    (by linarith only [hg,hy]) (hg.le.trans hd') hb hN
  have hg₀ := pos_of_mul_pos_left ((floorAt_pos hR).trans hf') (he.ahead h i).le
  apply admit_dim hk hs hr hc.1 hc.2 hx he hwin (solid h T.standard.1 hg₀) (floorAt_pos hR)
  · rwa [pole_jump h T.standard.1 hw,Strand.vertical h T.standard.1]
  rw [pole_jump h T.standard.1 hw,Strand.vertical h T.standard.1]
  refine (mul_lt_mul_of_pos_right (hg.trans_le ha') (he.ahead h i)).trans_le ?_
  rw [mul_assoc,mul_comm (y i)]
  exact mul_le_of_le_one_right ha.le (after_tower T.cut T.standard h he.tall i he.wide hw)

end Helm

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
