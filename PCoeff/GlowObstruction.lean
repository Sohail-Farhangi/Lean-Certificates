module

public import PCoeff.GlowTall

/-! # Clearance obstruction to a small residual displacement -/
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


theorem obstruction (hk : 3 ≤ k) (h : Walk p l q) (hc : Cushion p l x R K)
    (hp : p.Valid) (hz : z ∈ cone p) (hw : Widths l x X)
    (hK : 1 ≤ K) (hd : 0 ≤ d) (hb : d ≤ b)
    (hB : (2*K)^5*b ≤ R)
    (hx : ∀ j, R < x j) (hi : X i ≤ b)
    (hs : k*(2*a*((2*K)^5*b)) < (height p z ⬝ᵥ x)*d)
    (ht : Bound p x z d a) : False := by
  have he : (2*K)^5*b = upScale K (four K b) := by unfold four both upScale; ring
  rw [he] at hB hs
  have hb' := both_le hK (hd.trans hb)
  have h₁ : b ≤ four K b := hb'.trans (both_le hK ((hd.trans hb).trans hb'))
  have h₂ := (hd.trans hb).trans h₁
  have h₃ := (up_le hK h₂).trans hB
  have hr : four K b * K ≤ R := by unfold upScale at hB; linarith only [hB,h₂,h₃]
  obtain ⟨M,N,r,y,_,hM,wM,hN,wN,cN,hy,hY⟩ :=
    hc.cross h hw h₂ hr (fun j ↦ h₃.trans_lt (hx j)) (hi.trans h₁)
  obtain ⟨j,hj⟩ := tall hM hp wM hz hd hY hs
  exact barred hk hN cN (hM.valid hp) (undo_cone hM hp hz) wN hK hd hb h₃ hy hi hj
    (ht.later hM wM)

end Glow
end Gate
end Strand
end Hinge
end Prism
end PMix.Fixed
