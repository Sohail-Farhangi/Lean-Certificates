module

public import PCoeff.FlareBuffer
public import PCoeff.FlareRelative

/-! # A visit excludes all accurate comparisons at the resolved scale -/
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
namespace Flare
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


def Safe (T : Shining π) (H : Block T.row T.L T.R 1) (x z : Space k) (g u : ℝ) :=
  Precision T (widthMap H x) z u (g/2) (tariff' T*u*g) ∧
    ¬ Near (T:=T) H x z u (tariff' T*u*g)

def Affordable (T : Shining π) (u v g b : ℝ) :=
  k*(2*(wallRate T*v)*(sizeCost k (Hinge.size u)*amp T)) < T.eps ∧
    sizeCost k (Hinge.size u)*(amp T*(tariff' T*v*g)) ≤ Glow.width u*b

theorem cost_ge (hL : 1 ≤ L) (k : ℕ) : 1 ≤ sizeCost k L :=
  one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (one_le_pow₀ hL)))

theorem paid (h : Site T.row) (P : Port T.row T.L T.R h.chart.val)
    (hk : 4 ≤ k) (hr : Solitary T.row)
    (he : Entrance T (widthMap P.block x) z) (hx : x ∈ slice T.R)
    (hu : 1 ≤ Hinge.size u) (hL : k ≤ Hinge.size u)
    (ha : (widthMap P.block x,z) ∈ h.modest P δ Q u)
    (hc : Roomy h.chart.val h.w N₀ u (undo P.start (widthMap P.block x)))
    (hn : (widthMap P.block x,z) ∉ Cavity.cloud T.row T.L T.R ((1+2*cloudCost k 0)*u))
    (hδ : 0 < δ) (hk' : k*δ ≤ 1)
    (hg : spanLen h.after (undo P.start (widthMap P.block x)) = g)
    (hv : 0 ≤ u₂) (hb : Affordable T u u₂ g (undo P.start (widthMap P.block x) h.w)) :
    Safe T P.block x z g u₂ := by
  subst g
  have hw := P.widths T.cut ha.1.1
  have hk₀ : 1 ≤ (Hinge.size u ^ 3)^k := one_le_pow₀ (one_le_pow₀ hu)
  refine ⟨?_,forbid hk hr hx he hv P.left hw P.right P.form
    (buffered h P hu hL ha hc) hk₀ hc.1 hb.2 hb.1⟩
  have hg₀ := Order.span_pos (P.left.width_iff.mp hw).1 h.active
  have h₀ := price' T
  have hh := le_mul_of_one_le_left (mul_nonneg (mul_nonneg h₀.le hv) hg₀.le) (ample' T)
  have hh' := hh.trans (le_mul_of_one_le_left ((mul_nonneg (mul_nonneg h₀.le hv) hg₀.le).trans hh)
    (cost_ge hu k))
  exact relative_bound hk hr he hv P.left hw h.layout h.active (h.available T.standard)
    (h.solitary hr) ha.1.2.1 (fun hh ↦ hn (mem_iUnion.mpr ⟨(h.chart,h.w,h.side),
      mem_iUnion.mpr ⟨P,ha.1.1,hh⟩⟩)) ha.1.2.2.1 hδ hk'
    (fun j ↦ (hh'.trans hb.2).trans_lt (hc.1 j))

end Flare

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
