module

public import PCoeff.BowerCompare

/-! # Two different winners have incommensurable absolute jumps -/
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
namespace Bower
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

open Spark
variable {u₁ u₂ : ℝ} {v₁ v₂ : Space k}

open Ember Glow
variable {κ : ℝ}

open Flare
variable {B' F' : ℝ}

open Riding.Ports
variable {ε : ℝ}

open Cairn Traverse.Bank.Trove
variable {b₂ b₃ : ℝ}

variable {B₀ Q₀ U₀ A₂ E₂ : ℝ}


def FreePair (g b : ℝ) := ∀ m n : ℕ, 0 < m → 0 < n → m*g ≠ n*b

theorem free (hp : p.Valid) (hs : Simple p) (hx : Independent x)
    (hz : ∀ m, 0 < height p z m) (he : Ends p i o)
    (hl : Walk p l q) (hw : Widths l x y)
    (hz' : 0 < height q (undo l z) j) (hn : i ≠ j) :
    FreePair |p.jump x i| |q.jump y j| := by
  intro m n hm hn' heq
  obtain ⟨U,hu⟩ := Riding.Wake.word [] i m
  obtain ⟨V,hv⟩ := Riding.Wake.word l j n
  simp only [pole,product,List.map_nil,List.prod_nil,one_mulVec] at hu
  have hh : height p (vector U) = height p (vector V) := by
    refine compare_abs hp hx (vector_grid _) (vector_grid _) (z:=z) ?_ ?_ ?_
    · rw [hu,dotProduct_smul,dotProduct_single,mul_one,smul_eq_mul]
      exact mul_pos (by positivity) (hz _)
    · rw [hv,dotProduct_smul,vertical hl hp,smul_eq_mul]
      exact mul_pos (by positivity) hz'
    rw [hu,hv,dotProduct_smul,dotProduct_smul,dotProduct_single,mul_one,
      pole_jump hl hp hw,smul_eq_mul,smul_eq_mul,abs_mul,abs_mul,Nat.abs_cast,Nat.abs_cast]
    exact heq
  have hh' : multiple p (product ℝ l *ᵥ undo l ((n:ℝ) • pole l j)) i := by
    refine ⟨m,hm,?_⟩
    rw [cancel hl,← hv,← hh,hu]
    exact map_smul (row p) (m:ℝ) (Pi.single i 1)
  exact hn (one_run hl hp hs he hz hh' (Riding.Wake.power hl hn')).1.symm

end Bower

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
