module

public import PCoeff.MoorFacing
public import PCoeff.PrismIncident

/-! # At a standard cut all remaining labels have both probes -/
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


theorem head_score (hn : (i::A).Nodup) (hm : m ≠ i) :
    readFlag (i::A) m (Pi.single i 1) = 1 := by
  have hi := (List.nodup_cons.mp hn).1
  change position _ _ _ = _
  simp [position,hm,pos_other _ hi]

theorem standard_interior (hp : p.Valid) (ht : p.top = j :: (A++[i]))
    (hb : p.bottom = i :: (B++[j])) (hm : m ∈ Basin.outer i j) : InteriorAt p i j m := by
  refine ⟨hm,?_⟩
  simp [Basin.outer] at hm
  have hu := hp.1
  have hd := hp.2.1
  have h₁ := (hp.2.2 m).1
  have h₂ := (hp.2.2 m).2
  rw [ht] at hu h₁
  rw [hb] at hd h₂
  rw [ht,hb]
  exact ⟨head_score hd hm.2,Pairs.before_last (A:=i::B) hd h₂ (Ne.symm hm.1),
    head_score hu hm.1,Pairs.before_last (A:=j::A) hu h₁ (Ne.symm hm.2)⟩

end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
