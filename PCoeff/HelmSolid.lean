module

public import PCoeff.HelmUnit
public import PCoeff.StrandSame

/-! # Primitive periods are preserved by the dominant-column reduction -/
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


def Solid (p : Rows (Fin k)) (f : Fin k → ℝ) :=
  ∀ b : Fin k → ℝ, Grid b → ∀ c : ℝ, 1 ≤ c →
    height p f = height p (c • b) → c = 1

theorem solid (h : Walk p M q) (hp : p.Valid)
    (hj : 0 < |q.jump y i|) : Solid p (pole M i) := by
  have hu : height q (Pi.single i 1) ≠ 0 := by
    intro he
    have ht := Arc.dual (h.valid hp) y (Pi.single i 1)
    rw [dotProduct_single,mul_one,he,zero_dotProduct] at ht
    exact (abs_pos.mp hj) ht
  exact fun _ hg _ hc he ↦ indivisible h hp hg hc he hu

theorem identical (h : Walk p M q) (hp : p.Valid) (hw : Widths M x y)
    (hs : Solid p f) (hm : multiple q (undo M f) i) (z : Fin k → ℝ) :
    p.jump x ⬝ᵥ f = q.jump y i ∧ height p z ⬝ᵥ f = height q (undo M z) i := by
  obtain ⟨c,hc,he⟩ := Strand.column h hp hm
  have hf := hs _ (pole_grid M i) _ hc he
  have ht := measured hp he x z
  rw [hf,one_mul,one_mul] at ht
  rw [← pole_jump h hp hw,← vertical h hp]
  exact ht

end Helm

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
