module

public import PCoeff.GlowDrop
public import PCoeff.GlowGrows

/-! # Adding a tall label at the next pair of thresholds -/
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


variable {U₀ : Set (Fin k)} {n₀ : Fin k}

def both (K b : ℝ) := upScale K (upScale K b)

theorem both_le (hK : 1 ≤ K) (hb : 0 ≤ b) : b ≤ both K b :=
  (up_le hK hb).trans (up_le hK (hb.trans (up_le hK hb)))

theorem Cushion.next (h : Walk p l q) (hc : Cushion p l x R K)
    (hp : p.Valid) (hz : z ∈ cone p) (hw : Widths l x X)
    (hK : 1 ≤ K) (hb : 0 ≤ b) (hB : both K b ≤ R)
    (hx : ∀ j, both K b < x j) (hi : X i ≤ b)
    (hn : n₀ ∉ U₀) (hj : j ∈ U₀)
    (hd : 0 ≤ d) (hs : ∀ m ∈ U₀, a < height p z m*d) :
    ∃ M N r y m, l = M++N ∧ Walk p M r ∧ Widths M x y ∧ Walk r N q ∧ Widths N y X ∧
      Cushion r N y R K ∧ (∀ j, b < y j) ∧ m ∉ U₀ ∧ a < height r (undo M z) m*d := by
  obtain ⟨M,N,V,r,t,y,Y,he,h₁,w₁,h₂,w₂,h₃,w₃,c₃,h₄,h₅,h₆⟩ :=
    hc.drop h hw hK hb hB hx hi
  obtain ⟨m,hm,ht⟩ := grows h₁ h₂ hp hz w₁ w₂ hn hj (h₄ _) (h₅ _) hd hs
  exact ⟨M++N,V,t,Y,m,he,h₁.append h₂,Bay.Cliff.widen h₁ w₁ h₂ w₂,h₃,w₃,c₃,h₆,hm,ht⟩

end Glow
end Gate
end Strand
end Hinge
end Prism
end PMix.Fixed
