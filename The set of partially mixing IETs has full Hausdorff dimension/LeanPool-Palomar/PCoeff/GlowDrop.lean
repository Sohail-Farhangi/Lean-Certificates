module

public import PCoeff.GlowCross
public import PCoeff.ShaleUseful

/-! # Two complete width drops between controlled scales -/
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


def upScale (K b : ℝ) := 2*(b*K)

theorem up_le (hK : 1 ≤ K) (hb : 0 ≤ b) : b ≤ upScale K b :=
  (le_mul_of_one_le_right hb hK).trans (le_mul_of_one_le_left
    (mul_nonneg hb (zero_le_one.trans hK)) (by norm_num))

theorem Cushion.drop (h : Walk p l q) (hc : Cushion p l x R K)
    (hw : Widths l x X) (hK : 1 ≤ K) (hb : 0 ≤ b) (hB : upScale K (upScale K b) ≤ R)
    (hx : ∀ j, upScale K (upScale K b) < x j) (hi : X i ≤ b) :
    ∃ M N V r t y Y, l = (M++N)++V ∧ Walk p M r ∧ Widths M x y ∧
      Walk r N t ∧ Widths N y Y ∧ Walk t V q ∧ Widths V Y X ∧ Cushion t V Y R K ∧
      (∀ j, y j < x j) ∧ (∀ j, Y j < y j) ∧ ∀ j, b < Y j := by
  have hb' := up_le hK hb
  have ht := hb.trans hb'
  have he := up_le hK ht
  have hr : upScale K b * K ≤ R := by unfold upScale at *; linarith only [hB,he,ht]
  have hr' : b*K ≤ R := (mul_le_mul_of_nonneg_right hb' (zero_le_one.trans hK)).trans hr
  obtain ⟨M,L,r,y,rfl,h₁,w₁,h₂,w₂,c₂,h₃,h₄⟩ :=
    hc.cross h hw ht hr (fun j ↦ he.trans_lt (hx j)) (hi.trans hb')
  obtain ⟨N,V,t,Y,rfl,h₅,w₅,h₆,w₆,c₆,h₇,h₈⟩ := c₂.cross h₂ w₂ hb hr' (fun j ↦ hb'.trans_lt (h₃ j)) hi
  exact ⟨M,N,V,r,t,y,Y,(List.append_assoc ..).symm,h₁,w₁,h₅,w₅,h₆,w₆,c₆,
    fun j ↦ (h₄ j).trans_lt (hx j),fun j ↦ (h₈ j).trans_lt (h₃ j),h₇⟩

end Glow
end Gate
end Strand
end Hinge
end Prism
end PMix.Fixed
