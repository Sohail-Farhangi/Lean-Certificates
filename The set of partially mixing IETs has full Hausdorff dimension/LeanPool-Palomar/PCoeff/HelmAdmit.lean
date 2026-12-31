module

public import PCoeff.GateLoose
public import PCoeff.HelmEntry
public import PCoeff.HelmReceive

/-! # A fixed band of nonzero small products of primitive periods is negligible -/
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


open Bay.Helm

theorem admit_dim (hk : 4 ≤ k) (ht : Peak.Symmetric T) (hr : Solitary T.row)
    (hu : Gently T.toChanneled u)
    (hb : ∀ s t : ℝ, |s| * t < a → Peak.Channeled.Spot.bill T.toChanneled s t u <
      (1/2)*(Speed.length T.L)⁻¹)
    (hx : x ∈ slice T.R) (he : Entrance T (widthMap H x) z)
    (hf : Wins H u x z f)
    (hs : Bay.Helm.Solid T.row f) (hδ : 0 < δ)
    (hg : δ < |T.row.jump (widthMap H x) ⬝ᵥ f| * (height T.row z ⬝ᵥ f))
    (hl : |T.row.jump (widthMap H x) ⬝ᵥ f| * (height T.row z ⬝ᵥ f) < a) :
    (widthMap H x,z) ∈ dimVisits T.row T.L T.R δ u := by
  have hh := (area_normal T.cut T.standard he.wide he.tall).1
  rw [dotProduct_comm] at hh
  have hc := (hb _ _ hl).trans_le (mul_le_mul_of_nonneg_left hh (by norm_num))
  have hp := (fee_pos T.cut).le.trans hh
  obtain ⟨q,v,y,i,j,hv,hn,hv',hi,hq,hw,he',hs',ht',hl',hm,ha⟩ := solid_run (C:=T.toChanneled)
    hr hx he.tall hu hf hs rfl rfl (hc.trans_le (mul_le_of_le_one_left hp (by norm_num)))
  rw [hs',ht'] at hg
  exact receive_dim T.cut hx hq hv hv' (he.enters_dim hk ht hr hq hw hi hn he' hu hl' hm.2 hδ hg
    (ha.trans hc))

end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
