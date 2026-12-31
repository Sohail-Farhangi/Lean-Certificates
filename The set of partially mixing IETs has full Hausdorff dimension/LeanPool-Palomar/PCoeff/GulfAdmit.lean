module

public import PCoeff.GulfUnique

/-! # A sufficiently small product gives an encounter with no larger displacement -/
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


def Below (T : Shining π) (a u : ℝ) :=
  Gently T.toChanneled u ∧ ∀ s t : ℝ, |s| * t < a →
    Peak.Channeled.Spot.bill T.toChanneled s t u < (1/2)*(Speed.length T.L)⁻¹

theorem admit (hk : 4 ≤ k) (ht : Peak.Symmetric T) (hr : Solitary T.row)
    (hu : Below T a u) (hx : x ∈ slice T.R) (he : Entrance T (widthMap H x) z)
    (hf : Wins H u x z f)
    (hs : s = T.row.jump (widthMap H x) ⬝ᵥ f) (hT : t = height T.row z ⬝ᵥ f)
    (hl : |s| * t < a) :
    ∃ g, Encounter T H x z g u ∧ g ≤ |s| ∧ (Helm.Solid T.row f → g = |s|) := by
  have hh := (area_normal T.cut T.standard he.wide he.tall).1
  rw [dotProduct_comm] at hh
  have hc := (hu.2 _ _ hl).trans_le (mul_le_mul_of_nonneg_left hh (by norm_num))
  have hp := (fee_pos T.cut).le.trans hh
  obtain ⟨q,v,y,i,j,m,hv,hq,hw,hi,hd,hm,h₀,h₁,_,ha⟩ := dominant_hit (C:=T.toChanneled)
    hr hx he.tall hu.1 hf hs hT (hc.trans_le (mul_le_of_le_one_left hp (by norm_num)))
  let A : Spot T.toChanneled := ⟨widthMap H x,z,he.wide,he.tall⟩
  have hy : 1 ≤ Peak.Channeled.Spot.stretch T.toChanneled t := hT.symm ▸ (A.time_pos hu.1 hf.2).2.1
  have h₂ := (Peak.Channeled.Spot.twice T.toChanneled hu.1 (zero_lt_one.trans_le hy) s).trans_lt hd
  have h₃ : |q.jump y i| ≤ |s| := by
    rw [h₁,abs_mul,Nat.abs_cast]
    exact le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast (show 1 ≤ m from h₀))
  have hwin := wins T.cut T.standard hr hq hw hi he.tall hm (by rw [← hs]; exact h₂) hf
  obtain ⟨r,M,Y,o,hM,h₄,h₅,h₆,h₇,h₈,h₉⟩ := rewind hq hw hi
  obtain ⟨hl',ha'⟩ := first_charge hq T.standard.1 hw h₄ h₅ h₈ h₉
    (source_base T.cut T.standard he.tall).1 (by linarith only [h₃,h₂]) (ha.trans hc)
  have h₁₀ := (Strand.same hq T.standard.1 hw h₄ h₅ h₈ z).1
  rw [← h₈] at hwin
  have hn := internal hx he.tall hu.1 h₄ h₅ h₆ hwin
  refine ⟨|r.jump Y i|,encounter hx h₄ (hM.trans hv) hn.2
    (report he hk ht hr h₄ h₅ h₇ hn.1 h₆ hu.1 hl' hwin.2 ha'),by rwa [h₁₀],?_⟩
  intro hf'
  rw [h₁₀,hs,(Helm.identical hq T.standard.1 hw hf' hm z).1]

end Gulf

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
