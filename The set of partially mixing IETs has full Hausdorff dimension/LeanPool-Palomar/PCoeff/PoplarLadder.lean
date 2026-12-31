module

public import PCoeff.PoplarPrices

/-! # A ladder with prescribed separation at each level -/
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


structure StepSize (T : Shining π) (Q b : ℝ) where
  B : ℝ
  C : ℝ
  E : ℝ
  N : ℕ
  hp : Prices T Q b B C E N

def widthBound (s : StepSize T Q b) (L : ℝ → ℝ → ℝ) :=
  max (max s.B (L s.B s.E)) (max (Poplar.fare k s.N) (2*toll k s.N b))

theorem large_step (T : Shining π) (hQ : wallRate T ≤ Q) (b v : ℝ) :
    ∃ s : StepSize T Q b, v ≤ s.B := by
  obtain ⟨C,E,N,hp⟩ := prices T hQ b (le_max_left 2 v)
  exact ⟨⟨_,C,E,N,hp⟩,le_max_right ..⟩

theorem ladder (T : Shining π) (hQ : wallRate T ≤ Q) (b v : ℝ) (L : ℝ → ℝ → ℝ) :
    ∃ s : Fin (k+1) → StepSize T Q b, (∀ n, v ≤ (s n).B) ∧
      ∀ n m, n < m → widthBound (s n) L ≤ (s m).B := by
  choose bigger hb using large_step T hQ b
  let w : ℕ → StepSize T Q b := Nat.rec (bigger v)
    (fun _ s ↦ bigger (widthBound s L))
  have h (n : ℕ) : widthBound (w n) L ≤ (w (n+1)).B := hb _
  have hm : Monotone (fun n ↦ (w n).B) := monotone_nat_of_le_succ fun n ↦
    (show (w n).B ≤ widthBound (w n) L from (le_max_left ..).trans (le_max_left ..)).trans (h n)
  exact ⟨fun n ↦ w n.val,fun n ↦ (hb v).trans (hm (Nat.zero_le n.val)),
    fun n m hnm ↦ (h n.val).trans (hm (Nat.succ_le_of_lt hnm))⟩

end Poplar

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
