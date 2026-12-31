module

public import PCoeff.GulfEncounter
public import PCoeff.GulfNarrow
public import PCoeff.GulfShort

/-! # An encounter outside the compact cloud is deep inside the full return -/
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
namespace Gulf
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


theorem Encounter.deep (he : Encounter T H x z g u)
    (hk : 4 ≤ k) (ht : Peak.Symmetric T) (hr : Solitary T.row)
    (hx : x ∈ slice T.R) (hz : z ∈ source T.row T.L) (hD : 0 ≤ D)
    (hc : (widthMap H x,z) ∉ Cavity.cloud T.row T.L T.R ((1+2*cloudCost k D)*u)) :
    D*T.eps < den H x * g := by
  obtain ⟨h,P,rfl,ha,rfl⟩ := he
  have hw := P.widths T.cut ha.1
  have hh := face_cone h.side (undo_cone P.left T.standard.1 (source_base T.cut T.standard hz).1)
  have hn := narrow hk (h.solitary hr) (h.available T.standard) h.layout h.active
    (P.left.width_iff.mp hw).1 hh ha.2 hD
    (fun hf ↦ hc (mem_iUnion.mpr ⟨(h.chart,h.w,h.side),
      mem_iUnion.mpr ⟨P,ha.1,hf⟩⟩))
  obtain ⟨j,hj⟩ := hn
  have hd : 0 < den P.block x := mass_pos (T.cut.loop P.block).positiveColumns.col hx.2
  have hw' : Widths P.rest (undo P.start (widthMap P.block x)) ((den P.block x)⁻¹ • x) := by
    have hv := unscaled T.cut hx P.block
    rw [P.form] at hv
    obtain ⟨hv',hh'⟩ := (P.left.append P.right).width_iff.mp hv
    rw [product_append,← mulVec_mulVec] at hh'
    refine P.right.width_iff.mpr ⟨hv',?_⟩
    exact (congrArg (undo P.start) hh').trans (cancel' P.left _)
  have hh' := ((ht.1 _ hx).1 j).trans ((inv_mul_le_iff₀ hd).mp (width_mono hw' j))
  exact (mul_le_mul_of_nonneg_left hh' hD).trans_lt
    ((mul_left_comm _ _ _).trans_lt (mul_lt_mul_of_pos_left hj hd))

end Gulf

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
