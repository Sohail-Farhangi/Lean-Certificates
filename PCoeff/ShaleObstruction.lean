module

public import PCoeff.ShaleWinning

/-! # The two possible types of terminal obstruction in a paid window -/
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


open Gate.Deck

def ThinTerminal (q : Rows (Fin k)) (σ : Side) (i : Fin k) (W : List (Fin k))
    (y v : Space k) (d R b : ℝ) :=
  (∀ m ∈ W, y m < d) ∧ spanLen W y < 2*d ∧ height q v i * (spanLen W y-d) ≤ b ∧
  d ≤ R*R*spanLen W y ∧ (∃ j ∈ W, d ≤ k*(R*R)*y j) ∧
  wing σ q v i * d ≤ k*(R*R)*b ∧
    ∀ m, i ≠ m → wing (Mirror.side σ) q v m * y m ≤ tariff R*b

def LowTerminal (q : Rows (Fin k)) (i : Fin k) (W : List (Fin k))
    (y v : Space k) (d R b : ℝ) :=
  ∃ C j V, W = (C++[j])++V ∧ 2*d < y j ∧ i ≠ j ∧
    (∀ m ∈ V, y m < d) ∧ spanLen V y < 2*d ∧ height q v i * (spanLen V y-d) ≤ b ∧
    y i < y j + spanLen V y + d ∧ R * (height q v j * d) < 1

theorem Chill.obstruction (hc : Chill T x z f d R u) (hk : 4 ≤ k) (hr : Solitary T.row)
    (hu : 0 ≤ u) (hf : Above T.row x z f (1-u))
    (h : Walk T.row l q) (hw : Widths l x y) (hn : ¬ Signed q (undo l f))
    (hh : WindowCost q y (undo l z) d (height T.row z ⬝ᵥ f) R (wallRate T*u))
    (hq : q = orient σ (A++[i]) (B++i::W)) (hne : W ≠ [])
    (hi : 1 ≤ R * (height q (undo l z) i * d))
    (hb : (k+1)*missed T.row x f ≤ height q (undo l z) i * d)
    (hl : 5*d ≤ y i)
    (he : 2*R*(wallRate T*u) < 1) (he' : 2*R*(k*(R*R)*(wallRate T*u)) < 1) :
    ThinTerminal q σ i W y (undo l z) d R (wallRate T*u) ∨
    LowTerminal q i W y (undo l z) d R (wallRate T*u) := by
  have h₁ : wallRate T*u < height q (undo l z) i * d := by
    have hR := zero_lt_one.trans_le hc.large
    apply lt_of_mul_lt_mul_left _ hR.le
    linarith only [hi,he,mul_nonneg hR.le (measureReal_nonneg.trans hc.payment)]
  rcases hc.choice hk hr hu hf h hw hn hh hq hi h₁
      (by linarith only [hl,hc.pos]) with ⟨ht,hg,hf'⟩|⟨C,j,V,hW,_,hij,ht,hg,hf',hy,hj⟩
  · obtain ⟨hg',hj⟩ := companion hc h hw hn hh hq hne hi hb hl hg.le
    have ht' (m) (hm : m ∈ W) := (ht m hm).le
    exact .inl ⟨ht,hg,hf',hg',hj,cheap_prefix hc hk hr hu hf h hw hn hh hq hne hi hb hl hg.le ht',
      winning_row hc hk hr hu hf h hw hn hh hq hne hi hb hl hg.le ht' he he'⟩
  exact .inr ⟨C,j,V,hW,by linarith only [hl,hy,hg],hij,ht,hg,hf',hy,hj⟩

end Cliff

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
