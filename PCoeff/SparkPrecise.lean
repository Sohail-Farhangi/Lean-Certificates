module

public import PCoeff.SparkOrient
public import PCoeff.SparkProbes

/-! # Eliminating intermediate shifts at a transition with two probes -/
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
namespace Spark
variable {E₀ : ℝ}


open Absolute.Frame
variable {n₀ N₀ : ℕ}

open Helm Cliff
variable {K L : ℝ}

open Boom

open Pier
variable {D F₀' : ℝ}

open Riding.Wake
variable {A₀ J₀ : ℕ} {b₁ c₁ h₁ : ℝ}

open Cape Riding.Rill PMix.SectionMap Radial.Upper

open Gulf
variable {F₁ F₂ : ℝ → Set (Joint k)} {P₁ P₂ : Set (ℝ × Joint k)} {C₁ : ℝ}

open Swell
variable {F₁' : ℝ} {m₁ n₁ : ℕ}

open Riding.Spray
variable {d₁ : ℝ}

open Gate.Deck
variable {d₂ A₁ G₁ T₁ H₁ : ℝ}

open Riding.Ports
variable {ε : ℝ}


theorem precise (hk : 4 ≤ k) (hr : Solitary T.row) (he : Entrance T x z)
    (hu : 0 ≤ u) (h : Walk T.row M q) (hw : Widths M x y)
    (hp : End (face β q) i B C) (hg : 0 < spanLen C y)
    (hb : 3*spanLen C y ≤ y i)
    (hv : Probes (face β q) y i C)
    (hb' : 0 ≤ b) (hm : ∀ m, b < y m)
    (hc : (3*spanLen C y)*(wallRate T*u) ≤ y i * height q (undo M z) i * b) :
    Precision T x z u (spanLen C y/2) b := by
  rcases hv with ⟨j,hj,hj',m,hm',hne⟩|⟨m,hm',hne⟩
  · obtain ⟨σ,A,hq⟩ := oriented hp
    have hl := mul_nonneg (zero_lt_two.trans (wallRate_large T)).le hu
    have hc' : wallRate T*u * (2*spanLen C y) ≤ y i * height q (undo M z) i * b := by
      linarith only [hc,mul_nonneg hl hg.le]
    exact (precision hk hr he hu h hw hq hg (by linarith only [hg,hb]) hj hm' hne
      hb' (hm m) hc').mono (by linarith)
  exact previous hk hr he hu h hw hg (hp.jump y) hm'.le
    (by linarith only [hm',hne]) hb hb' (hm m) hc

end Spark

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
