module

public import PCoeff.ReefCold

/-! # Reduction of Theorem C to cuts avoiding both terminal tests -/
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

open Basin.Moor.Loch.Point Riding.Sea.Shoal
namespace Bay
variable {D₁ : List (Fin k)}

theorem ColdTail.pins (he : ColdTail T) (hk : 4 ≤ k)
    (ht : Peak.Symmetric T) (hr : Solitary T.row) : NegligiblePins T := by
  intro a ha
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hp := half_pos hε
  obtain ⟨R,hR,_,hh⟩ := he a ha _ hp
  have hb := negligible hk ht hr R
  filter_upwards [unit_small,hh,cold_sum hk ht hr ha hR,hb.eventually (gt_mem_nhds hp)]
    with u hu hf hs hg
  have h₀ : 0 ≤ massRatio T.row T.L T.R (residue T a) u :=
    div_nonneg measureReal_nonneg (scale_pos k hu).le
  rw [Real.dist_eq,sub_zero,abs_of_nonneg h₀]
  exact hs.trans_lt ((add_lt_add_of_le_of_lt hf hg).trans_eq (add_halves ε))

end Bay


end Gate

end Strand

end Hinge


open Peak Hinge.Strand

def ColdEstimate := ∀ k, 4 ≤ k → ∀ (π : Equiv.Perm (Fin k)) (S : Shining π),
  Peak.Symmetric S → Solitary S.row → Gate.Bay.ColdTail S

theorem theoremC_of_cold (h : ColdEstimate) : TheoremC := by
  apply theoremC_of_pinned
  intro k hk π S ht hs
  exact (h k hk π S ht hs).pins hk ht hs

end Prism
end PMix.Fixed
