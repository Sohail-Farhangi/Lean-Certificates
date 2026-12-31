module

public import PCoeff.GlowPass
public import PCoeff.GlowSwitch

/-! # Two complete blocks enlarge the set of tall labels -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q : Rows (Fin k)} {i j o w : Fin k}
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

open Dusk
variable {D b₁ : ℝ}

open Plume
variable {P : Plan k} {η K : ℝ} {F : ℝ → Set (Joint k)}


namespace Glow
variable {N₀ : ℕ}


variable {r : Rows (Fin k)} {U₀ : Set (Fin k)}

theorem grows (h : Walk p M q) (h' : Walk q N r)
    (hp : p.Valid) (hz : z ∈ cone p)
    (hw : Widths M x y) (hw' : Widths N y Y)
    (hi : i ∉ U₀) (hj : j ∈ U₀) (ha : y i < x i) (hb : Y j < y j)
    (hd : 0 ≤ d) (hs : ∀ m ∈ U₀, a < height p z m*d) :
    ∃ m ∉ U₀, a < height r (undo (M++N) z) m*d := by
  by_contra! hn
  apply switch h h' hw hw' hi hj ha hb
  intro e he hm
  by_contra ht
  exact (hs _ hm).not_ge ((mul_le_mul_of_nonneg_right (pass (h.append h') hp hz he) hd).trans
    (hn e.loser ht))

end Glow
end Gate
end Strand
end Hinge
end Prism
end PMix.Fixed
