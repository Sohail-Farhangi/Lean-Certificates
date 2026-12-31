module

public import PCoeff.FlareShield

/-! # Recovering the short comparison of an encounter -/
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


def Witness (T : Shining π) (x z : Space k) (g u δ : ℝ) :=
  0 < g ∧ g ≤ T.eps ∧ ∃ v, Above T.row x z v (1-u) ∧ g = |T.row.jump x ⬝ᵥ v| ∧
    0 < height T.row z ⬝ᵥ v ∧ g*(height T.row z ⬝ᵥ v) ≤ δ

theorem witness (hk : 4 ≤ k) (ht : Peak.Symmetric T) (hr : Solitary T.row)
    (he : Entrance T (widthMap H x) z) (hf : Encounter T H x z g u)
    (hs : (widthMap H x,z) ∉ strays T.row T.L T.R δ Q u)
    (hδ : 0 < δ) (h₁ : δ ≤ T.eps) :
    Witness T (widthMap H x) z g u δ := by
  obtain ⟨h,P,rfl,ha,rfl⟩ := hf
  have hw := P.widths T.cut ha.1
  have hm : (widthMap P.block x,z) ∈ h.modest P δ Q u := by
    by_contra hc
    exact hs (mem_iUnion.mpr ⟨h,mem_iUnion.mpr ⟨P,ha,hc⟩⟩)
  let Y := undo P.start (widthMap P.block x)
  have hy := (P.left.width_iff.mp hw).1
  have hg : spanLen h.after Y ≤ δ * Y h.w := hm.1.2.2.1.2.1
  have hx' := slice_normal T.cut he.wide
  have hb : Y h.w ≤ 1 := (Edge.width_mono hw h.w).trans
    ((Finset.single_le_sum (fun b _ ↦ (hx'.1 b).le) (Finset.mem_univ h.w)).trans_eq hx'.2)
  have hd := hg.trans ((mul_le_of_le_one_right hδ.le hb).trans h₁)
  have hz' : (Y,direct h.side (undo P.start z)) ∈
      Axis.key (face h.side h.chart.val) h.w h.after u := ha.2
  obtain ⟨h₀,hg',hl,_,hv⟩ := hz'
  have hv' := he.ahead P.left
  refine ⟨hg',hd,pole P.start h.w,?_,?_,?_,?_⟩
  · apply (he.above_iff hk ht hr P.left hw h.layout h₀ hg' hl hd).mpr
    simpa only [face_height] using hv
  · rw [pole_jump P.left T.standard.1 hw,← face_jump h.side,h.layout.jump,abs_neg,
      abs_of_pos hg']
  · rw [vertical P.left T.standard.1]; exact hv' h.w
  rw [vertical P.left T.standard.1]
  have hh := (area_normal T.cut T.standard he.wide he.tall).2
  rw [← conserved P.left T.standard.1 hw] at hh
  have hm' := (Finset.single_le_sum
    (fun j _ ↦ mul_nonneg (hv' j).le (hy j).le) (Finset.mem_univ h.w)).trans hh
  refine (mul_le_mul_of_nonneg_right hg (hv' h.w).le).trans ?_
  rw [mul_assoc,mul_comm (Y h.w)]
  exact mul_le_of_le_one_right hδ.le hm'

end Flare

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
