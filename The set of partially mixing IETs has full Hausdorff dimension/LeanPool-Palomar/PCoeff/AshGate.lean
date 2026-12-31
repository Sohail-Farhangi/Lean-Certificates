module

public import PCoeff.AshSingle
public import PCoeff.PoplarLocate

/-! # Starting the time-free descent at the controlled height crossing -/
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
namespace Ash
variable {E₀ : ℝ}


open Absolute.Frame
variable {n₀ N₀ : ℕ}

open Helm Cliff
variable {K L : ℝ}

open Boom

open Pier


theorem scaled (h : 0 < Q*u) (hd : 0 < d) (ha : Q*u/d ≤ b) :
    1 ≤ (Q*u)⁻¹ * (b*d) := by
  rw [le_inv_mul_iff₀ h,mul_one]
  exact (div_le_iff₀ hd).mp ha

theorem from_gate (c₀ : Survey T H x z f d (Q*u)⁻¹ u)
    (h : 0 < Q*u) (hK : 12 ≤ K)
    (hh : Poplar.GateAt (2*Q) a b (4^(12*k+3)*K) u d T.row (spell H) (widthMap H x) z) :
    Opening T H x z d (Q*u)⁻¹ K [] := by
  obtain ⟨q,M,y,i,j,_,hM,hw,_,_,_,_,hl,hl',ht⟩ := hh
  have he : Opening T H x z d (Q*u)⁻¹ K M := by
    rcases le_or_gt (Q*u/d) (height q (undo M z) i) with hi|hi
    · exact c₀.broad hK hM hw (scaled h c₀.pos hi) hl.le
    have hj : Q*u/d ≤ height q (undo M z) j := by
      rw [mul_assoc 2,mul_div_assoc 2] at ht
      linarith only [hi,ht]
    exact c₀.broad hK hM hw (scaled h c₀.pos hj) (hl.trans hl').le
  obtain ⟨r,N,Y,i',j',_,hN⟩ := he
  exact ⟨r,N,Y,i',j',List.nil_prefix,hN⟩

end Ash

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
