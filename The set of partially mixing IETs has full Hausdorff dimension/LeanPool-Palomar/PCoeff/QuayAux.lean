module

public import PCoeff.QuayOrder
public import PCoeff.QuayBill
public import PCoeff.QuayObstruction

/-! # A high broad winner gives the auxiliary horizontal test after one win -/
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


theorem glint (ho : Break p i j A B C D₁ x z |s| R) (hc : z ∈ cone p)
    (hd : 0 < |s|) (hR : 0 ≤ R)
    (hs : Step p ⟨.top,i,j⟩ q) (hi : |s| ≤ y i) (he : ∀ m, m ≠ i → y m = x m)
    (hv : (⟨.top,i,j⟩ : Arrow (Fin k)).matrix ℝ *ᵥ v = z)
    (ht : Gully.Check q y v s u) (T : Shining π) :
    Glint p q i j C x z y v (margin T (levy T R)) s u := by
  have hh := push ho.rows.valid hs hi he hc hv
  have hj : |s| ≤ y j := by rw [he j ho.rows.different.symm]; exact ho.broad
  have hg := hh.strong hc hd hR ho.high
  have hw := signed hs ho.rows.valid v
  have hz : v ∈ cone q := cone_step hw (by rwa [hv])
  have h₂ : 2*R ≤ margin T (levy T R) :=
    (mul_le_mul_of_nonneg_left (show R ≤ levy T R from le_max_left ..)
      zero_le_two).trans (paired ..)
  have aux (m) (hm : 1 ≤ R*(height q v m * |s|)) :
      2 ≤ margin T (levy T R) * (height q v m * |s|) := by
    refine le_trans (b:=2*R*(height q v m * |s|)) ?_ (mul_le_mul_of_nonneg_right h₂
      (mul_nonneg (height_nn hz _) hd.le))
    rw [mul_assoc]
    simpa using mul_le_mul_of_nonneg_left hm zero_le_two
  obtain ⟨ha,hb⟩ := order_after ho.rows hs
  refine ⟨hs.valid ho.rows.valid,ha,⟨_,hb⟩,ht,hz,hi,hj,aux i hg.1,aux j hg.2,he,?_,?_⟩
  · intro m hm
    rw [← hv,Arrow.mul_other _ _ hm]
  intro m hm
  have hm' : m ≠ j := by rintro rfl; exact ho.rows.right.2.2.2.1 (List.mem_toFinset.mp hm)
  rw [← hv,height_step hw,Pairs.apply_row,Pairs.move,ite_eq_right hm']

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
