module

public import PCoeff.TwinRoom
public import PCoeff.BarrierFormula
public import PCoeff.FabricCalibrate

/-! # Realizing the primitive score formula at an entrance room -/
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
open Mosaic Thread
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


theorem model {m : Marks p} (hr : Room m x z d g) :
    ∃ (B₀ : Fabric.Sheet k) (Z : Floor B₀.axes p x z d B₀.put),
      Calibrated Z B₀.mput (height p z ⬝ᵥ x) := by
  obtain ⟨B₀,hp,hx,hz,hd,_⟩ := Fabric.Sheet.exists_of_room hr
  clear hr m
  subst p x z d
  exact ⟨B₀,B₀.floor,B₀.calibrated⟩

open Defect.Riding

theorem transfer {m : Marks p} (h : Walk p l q) (hf : Start p) (hw : Widths l x X)
    (hr : Room m x (product ℝ l *ᵥ z) d g)
    (he : Edge.Separated p (height p (product ℝ l *ᵥ z)))
    (hI : End q i B C) (hz : 0 ≤ ∑ j, z j) (hx : Independent X)
    (hs : 0 < spanLen C X) (hl : 2*spanLen C X < X i) (hd : spanLen C X ≤ d)
    (hp : ∀ j, 0 < height q z j) :
    Edge.value p x (product ℝ l *ᵥ z) (pole l i) (q.jump X i) =
      Barrier.tableScore q X z i C := by
  obtain ⟨B₀,_,hc⟩ := model hr
  have : MeasurableEq B₀.Points := by have := B₀.std; infer_instance
  rw [hI.jump,Barrier.formula h hf hw hr he hI hz hx hs hl hd hp hc]

end Gate


end Strand

end Hinge

end Prism
end PMix.Fixed
