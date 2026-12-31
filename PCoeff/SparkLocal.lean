module

public import PCoeff.SparkPrecise
public import PCoeff.SparkFinance

/-! # All comparisons shorter than half a regular gap have tiny displacement -/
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
namespace Spark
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

open Riding.Ports
variable {ε : ℝ}


theorem local_bound {u₁ : ℝ} (hk : 4 ≤ k) (hr : Solitary T.row) (he : Entrance T x z)
    (hu : 0 ≤ u) (h : Walk T.row M q) (hw : Widths M x y)
    (hp : End (face β q) i B C) (hg : C ≠ [])
    (ho : (interior (cone (face β q))).Nonempty)
    (hs : Solitary (face β q))
    (ha : (y,direct β (undo M z)) ∈ Axis.key (face β q) i C u₁)
    (hn : (y,direct β (undo M z)) ∉ Cavity.compacted (face β q) i
      ((1+2*cloudCost k 0)*u₁))
    (hl : Light (face β q) i C δ y (direct β (undo M z)))
    (hδ : 0 < δ) (hk' : k*δ ≤ 1)
    (hc : ∀ o, o ≠ i → ∀ m, speedAt u₁ * y o < y m)
    (ht : 2*tariff' T*u ≤ speedAt u₁) :
    Precision T x z u (spanLen C y/2) (tariff' T*u*spanLen C y) := by
  have hy := (h.width_iff.mp hw).1
  have hz := face_cone β (undo_cone h T.standard.1 (source_base T.cut T.standard he.tall).1)
  obtain ⟨j,hj,hh⟩ := leader hs hp hg hy hz ha le_rfl hn
  have hw' := Order.span_pos hy hg
  have h₀ := price' T
  have hb : 3 * spanLen C y ≤ y i := by
    have hk₃ : (3:ℝ) ≤ k := by exact_mod_cast (show 3 ≤ k by omega)
    linarith only [mul_le_mul_of_nonneg_right hk' (hy i).le,hl.2.1,
      mul_le_mul_of_nonneg_right hk₃ (mul_nonneg hδ.le (hy i).le)]
  refine precise hk hr he hu h hw hp hw' hb (probes hk ho hj hh) (by positivity)
    (cleared hj hc hu ht) (finance ?_ hu hw')
  have hv := half hy hz hδ.le hk' hl
  rw [face_height] at hv
  have hh' := (area_normal T.cut T.standard he.wide he.tall).1
  rw [(h.width_iff.mp hw).2,transport_area h T.standard.1] at hh'
  exact hh'.trans hv

end Spark

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
