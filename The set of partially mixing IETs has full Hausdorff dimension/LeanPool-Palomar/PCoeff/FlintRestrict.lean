module

public import PCoeff.FlintUnsigned
public import PCoeff.FlintPin

/-! # Pinning down both orientations outside the counted visits -/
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


open RankBand.Harbor

theorem pin (hk : 4 ≤ k) (ht : Peak.Symmetric T) (hr : Solitary T.row)
    (hu : Gently T.toChanneled u) (hh : Readied T.toChanneled a u)
    (hb : ∀ s t : ℝ, |s| * t < a → Peak.Channeled.Spot.bill T.toChanneled s t u <
      (1/2)*(Speed.length T.L)⁻¹) (ha : a ∈ Ioc (0:ℝ) (1/2))
    (hx : x ∈ slice T.R) (he : Entrance T (widthMap H x) z) (hf : Wins H u x z f)
    (hv' : (widthMap H x,z) ∉ visitors T.row T.L T.R u) : Pin H x z f a := by
  obtain ⟨q,M,N,y,heq,hN,h,hn,hw,hv,ho,hc⟩ :=
    choose_cut (C:=T.toChanneled) hx he.tall hu hf hh ha
  have hs := unsigned hk ht hr hu hb ha hx he hf hv' h hw hn hv heq ho
  refine ⟨q,M,N,y,heq,hN,h,hn,hw,hv,ho,Flint.closed hc,?_,hs⟩
  intro j
  by_contra! hj
  have hz := source_base T.cut T.standard he.tall
  have hz' (i) := (fee_pos T.cut).trans_le (source_floor T.cut T.standard he.tall i)
  let S : Spot T.toChanneled := ⟨_,_,he.wide,he.tall⟩
  exact hs (Flint.signed h T.standard.1 hw (slice_normal T.cut he.wide) hz'
    (fun i ↦ (height_le hz.1 i).trans_eq hz.2) (S.time_pos hu hf.2).1.le hj)

end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
