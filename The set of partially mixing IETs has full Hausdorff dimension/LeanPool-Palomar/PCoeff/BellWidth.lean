module

public import PCoeff.BellWide
public import PCoeff.BellBorders

/-! # Uniform width threshold without logarithmic inflation -/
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
namespace Bell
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

open Flare
variable {B' F' : ℝ}

open Riding.Ports
variable {ε : ℝ}


def beam (δ : ℝ) := max 8 (4/δ)

theorem limit_width (h : Site T.row) (P : Port T.row T.L T.R h.chart.val)
    (hk : 4 ≤ k) (ht : Peak.Symmetric T) (hr : Solitary T.row)
    (he : Entrance T (widthMap P.block x) z) (hx : x ∈ slice T.R)
    (hf : Wins P.block u x z f) (hp : Pin P.block x z f δ) (hδ : 0 < δ)
    (hD : 1 ≤ D) (ha : Torch.Range T D δ u)
    (hs : (widthMap P.block x,z) ∈ h.modest P b Q (D*u))
    (hc : Roomy h.chart.val h.w (Flare.power k+1) (D*u) (undo P.start (widthMap P.block x)))
    (ho : Rime.Open h.w h.after (Flare.power k) (D*u) (undo P.start (widthMap P.block x)))
    (hprec : 2*tariff' T*(2*u) ≤ speedAt (D*u))
    (hn : (widthMap P.block x,z) ∉ Cavity.cloud T.row T.L T.R ((1+2*cloudCost k 0)*(D*u)))
    (hb : 0 < b) (hk' : k*b ≤ 1)
    (hd : d = |T.row.jump (widthMap P.block x) ⬝ᵥ f|)
    (ht' : 0 ≤ height T.row z ⬝ᵥ f)
    (hg : g = spanLen h.after (undo P.start (widthMap P.block x))) (h₁ : g ≤ d) :
    undo P.start (widthMap P.block x) h.w < beam δ*d := by
  by_contra! hB
  let X := widthMap P.block x
  let y := undo P.start X
  have hw := P.widths T.cut hs.1.1
  have hy := (P.left.width_iff.mp hw).1
  have hg₀ : 0 < g := (Order.span_pos hy h.active).trans_eq hg.symm
  have hd₀ := hg₀.trans_le h₁
  have hd' := zero_lt_one.trans_le hD
  have h₂ : 8*d ≤ y h.w := (mul_le_mul_of_nonneg_right (le_max_left _ _) hd₀.le).trans hB
  have h₃ : 4*d ≤ δ*y h.w := by
    have hh := (div_le_iff₀ hδ).mp (show 4/δ ≤ beam δ from le_max_right _ _)
    linarith only [mul_le_mul_of_nonneg_right hh hd₀.le,
      mul_le_mul_of_nonneg_left hB hδ.le]
  obtain ⟨hl,hw'⟩ := borders h _ hy hc ho ha.high ha.well
  rw [← hg] at hl hw'
  obtain ⟨hB',ha',hc',hu'⟩ := Bell.fit hD ha.pos hg₀ h₁ ha.well
    (by linarith only [h₂,hd₀]) hl hw' ha.budget
  have htoll := Torch.toll_pos ha.pos (mul_pos hd' ha.pos) hg₀ h₁
  have hS := Flare.forbid hk hr hx he htoll.le P.left hw P.right P.form
    (Flare.buffered h P ha.well ha.high hs hc)
    (one_le_pow₀ (one_le_pow₀ ha.well)) hc.1 hB' ha'
  have he₀ : ∀ n : ℕ, |d-n*g| ≤ g/2 → |d-n*g| ≤ tariff' T*(2*u)*g := by
    rw [hd,hg]
    intro n hn₀
    exact Bell.local_bound hk hr he ha.pos.le P.left hw h.layout h.active
      (h.available T.standard) (h.solitary hr) hs.1.2.1
      (fun hh ↦ hn (mem_iUnion.mpr ⟨(h.chart,h.w,h.side),mem_iUnion.mpr ⟨P,hs.1.1,hh⟩⟩))
      hs.1.2.2.1 hb hk' hs.1.2.2.2.1.2.1 hprec hf.2
      (by rw [← hd]; linarith only [h₂,hd₀]) hn₀
  have h₄ := rate_bound he ha.pos.le hf.2 rfl
  rw [← hd,volumeLoss,← missed_eq T.standard.1 (slice_normal T.cut he.wide).1 rfl] at h₄
  have hm : d ≤ T.eps := (le_add_of_nonneg_right
    (show 0 ≤ missed T.row X f from measureReal_nonneg)).trans (h₄.trans ha.small.le)
  refine Bell.wide hk ht hr he hx hf hp hδ P.left hw h.layout h.active hs.1.2.1 hd ht' hg
    h₁ h₂ h₃ ?_ ha.pos.le (mul_pos hd' ha.pos).le hm le_rfl hu' hc' he₀ hS
  have hz : (y,direct h.side (undo P.start z)) ∈
      Axis.key (face h.side h.chart.val) h.w h.after (D*u) := hs.1.2.1
  have h₅ := hz.2.2.2.1
  rw [face_height,conserved P.left T.standard.1 hw] at h₅
  have h₆ := (area_normal T.cut T.standard he.wide he.tall).1.trans_lt h₅
  have h₇ := mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left hd₀.le).trans h₄)
    (by positivity : 0 ≤ 16*((k:ℝ)+1))
  unfold y X at h₆
  linarith only [h₇,ha.heat,h₆]

end Bell

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
