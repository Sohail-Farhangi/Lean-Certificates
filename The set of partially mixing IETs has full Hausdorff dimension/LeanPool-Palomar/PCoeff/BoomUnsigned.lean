module

public import PCoeff.BoomDuel

/-! # A distant terminal forces the unsigned alternative -/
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
namespace Boom
variable {E₀ : ℝ}


open Absolute.Frame
variable {n₀ N₀ : ℕ}

open Helm Cliff
variable {K L : ℝ}


theorem orient_ends (hp : q.Valid) (he : Ends q i j) :
    ∃ σ A B W, q = orient σ (A++[i]) (B++i::W) := by
  obtain ⟨σ,A,B,h⟩ := he
  have hi := (hp.losing σ).2 i
  rw [h,losing_orient] at hi
  obtain ⟨C,W,h',_⟩ := List.eq_append_cons_of_mem hi
  exact ⟨σ,A,C,W,by rwa [h'] at h⟩

theorem unsigned (hc : Chill T x z f d R u) (h : Walk T.row M q) (hw : Widths M x y)
    (hl : missed T.row x f < height q (undo M z) i * (y i-d)) (hg : 2*d ≤ |q.jump y i|) :
    ¬ Signed q (undo M f) := by
  intro hs
  have hz := source_base T.cut T.standard hc.entrance.tall
  have hx := slice_normal T.cut hc.entrance.wide
  rw [hc.shift,missed_eq T.standard.1 hx.1 rfl] at hl
  have hm := Flint.lock h T.standard.1 hw hx (fun m ↦ (height_le hz.1 m).trans_eq hz.2)
    (hc.entrance.ahead h i).le hl hs
  obtain ⟨n,hn,he,_⟩ := Traverse.Bank.period h T.standard.1 hw hm z
  have hu := hc.shift
  rw [he,abs_mul,Nat.abs_cast] at hu
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have he' := le_mul_of_one_le_left (abs_nonneg (q.jump y i)) hn'
  linarith only [hu,he',hg,hc.pos]

end Boom

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
