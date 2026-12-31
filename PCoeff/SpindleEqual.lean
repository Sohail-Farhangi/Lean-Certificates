module

public import PCoeff.TideReport
public import PCoeff.HarborRim

/-! # Uniqueness of tower coordinates including the base point -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace RankBand
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
open scoped Matrix
variable {k n m l : ℕ} {p : Rows (Fin k)} {x z f : Fin k → ℝ} {i j : Fin k}
  {a b c d r s t u v y : ℝ} {T : ℝ → ℝ} {U V : List (Fin k)}

open Prism.Hinge Prism.Hinge.Strand
variable {G : Set ℝ} {A : List (Fin k)}

variable {q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {y X v τ : Fin k → ℝ} {K : ℝ}


namespace Spindle
open Prism

open Harbor Tide Traverse Traverse.Region
variable {M N : ℕ} {S : Set ℝ}


variable {g : ℝ} {A₀ B₀ F : Set ℝ} {m₁ m₂ : ℕ}


theorem equal (h : Walk p l q) (hp : p.Valid) (hw : Widths l x y)
    (ha : a ∈ piece q.top y i) (hb : b ∈ piece q.top y j)
    (hm : m < (itinerary l i).length) (hn : n < (itinerary l j).length)
    (he : (p.iet x)^[m] a = (p.iet x)^[n] b) :
    i = j ∧ m = n ∧ a = b := by
  have h₀ : (i,m) = (j,n) := by
    by_contra hc
    have hd := h.level_disjoint hp hw hm hn hc
    exact Set.disjoint_left.mp hd (Set.mem_image_of_mem _ ha) ⟨_,hb,he.symm⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h₀
  refine ⟨rfl,rfl,?_⟩
  linarith only [h.shift hp hw ha hb hm.le,he]

end Spindle
end RankBand
end PMix.Fixed
