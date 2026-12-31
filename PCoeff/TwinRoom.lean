module

public import PCoeff.TwinChart
public import PCoeff.GateSite
public import PCoeff.PrismNonflat
public import PCoeff.RayAbove

/-! # Uniform entrance rooms in either orientation -/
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


theorem double_room (hk : 4 ≤ k) (hs : Standard p) (hr : Solitary p) (m : Marks p)
    (hd : 0 < d) (hg : d ≤ g) (hw : ∀ i, d ≤ x i)
    (hb : TwinBand p m.a m.b z g) (β : Bool) :
    ∃ n : Marks (face β p), Room n x (direct β z) d g := by
  cases β
  · exact ⟨m,hd,hg,hw,hb.1.1,hb.1.2⟩
  obtain ⟨n⟩ := marked (Mirror.standard hs)
    ((Mirror.solitary hr _ (reach_self _)).nonflat hk)
  have ha : n.a = m.b := by
    have he := n.axis.2.2.1.symm.trans m.axis.2.2.2
    exact (List.cons.inj he).1
  have hc : n.b = m.a := by
    have he := n.axis.2.2.2.symm.trans m.axis.2.2.1
    exact (List.cons.inj he).1
  refine ⟨n,hd,hg,hw,?_,?_⟩
  · intro i hi
    change Suspend.up (Shape.turn p) (-z) i ∈ _
    rw [ha] at hi
    rw [Mirror.upper]
    exact ⟨hb.1.2 i hi,hb.2 i hi⟩
  intro i hi
  change 4*g ≤ dn (Shape.turn p) (-z) i
  rw [hc] at hi
  rw [Mirror.lower]
  exact (hb.1.1 i hi).1

theorem sym_room (hk : 4 ≤ k) (ht : Peak.Symmetric T) (hr : Solitary T.row)
    (hx : x ∈ slice T.R) (hz : z ∈ source T.row T.L) (β : Bool) :
    ∃ g, ∃ n : Marks (face β T.row), Room n x (direct β z) T.eps g := by
  obtain ⟨g,hg,hb⟩ := ht.2 z hz
  exact ⟨g,double_room hk T.standard hr T.label T.small hg (ht.1 x hx).1 hb β⟩

end Gate


end Strand

end Hinge

end Prism
end PMix.Fixed
