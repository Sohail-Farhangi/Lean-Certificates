module

public import PCoeff.PoplarEarly
public import PCoeff.PoplarScales

/-! # Uniform constants for a guarded transition -/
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
namespace Poplar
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

open Riding.Glen
variable {r₁ : Rows (Fin k)}

open Riding.Alto

open Birch

open Beech Riding.Ria


structure Prices (T : Shining π) (Q b B C E : ℝ) (N : ℕ) : Prop where
  margin : wallRate T ≤ Q
  width : 2 ≤ B
  jump : k*B ≤ N
  height : wallRate T ≤ C
  reach : 16*need N*Q ≤ C
  reach' : Poplar.fare k N*Q ≤ C
  first : toll k N b ≤ C
  cost : Bank.costFactor k*B*Q+k*C ≤ E

theorem prices (T : Shining π) (hQ : wallRate T ≤ Q₀) (b : ℝ) (hB : 2 ≤ B₀) :
    ∃ C E N, Prices T Q₀ b B₀ C E N := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((k:ℝ)*B₀)
  let C := max (max (wallRate T) (16*need n*Q₀)) (max (Poplar.fare k n*Q₀) (toll k n b))
  refine ⟨C,_,n,hQ,hB,hn.le,?_,?_,?_,?_,le_rfl⟩
  · exact (le_max_left ..).trans (le_max_left ..)
  · exact (le_max_right ..).trans (le_max_left ..)
  · exact (le_max_left ..).trans (le_max_right ..)
  exact (le_max_right ..).trans (le_max_right ..)

theorem Prices.bounds (hp : Prices T Q₀ b B₀ C₁ E₀ N₀) (hu : 0 ≤ u)
    (hd : 0 < d) (hw : d ≤ wallRate T*u) :
    Bower.Bounds T d u (N₀*(Q₀*u)+1) (B₀*d) (Q₀*u/d) (C₁*u) N₀ := by
  have h₀ := mul_div_cancel₀ (Q₀*u) hd.ne'
  refine ⟨hd,le_mul_of_one_le_left hd.le (one_le_two.trans hp.width),?_,
    (one_le_div hd).mpr (hw.trans (mul_le_mul_of_nonneg_right hp.margin hu)),
    ?_,?_,mul_le_mul_of_nonneg_right hp.height hu⟩
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hp.jump hd.le
  · rw [mul_assoc _ d,h₀,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hp.reach hu
  rw [mul_assoc _ d,h₀]
  exact lt_add_one _

end Poplar

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
