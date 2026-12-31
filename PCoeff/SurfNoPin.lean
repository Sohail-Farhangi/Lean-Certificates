module

public import PCoeff.SurfBudget
public import PCoeff.SurfExclude

/-! # Terminal selection from the joint exclusions at two scales -/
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
namespace Surf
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

variable (h : Terms T a K δ L b c A₀ N₀ Q C₁ F₁' R)
include h


theorem Terms.no_pin (hx : x ∈ slice T.R) (hz : z ∈ inlet T.row T.L)
    (he : Entrance T (widthMap H x) z)
    (hf : Wins H u x z f) (hs : d = |T.row.jump (widthMap H x) ⬝ᵥ f|)
    (hl : δ ≤ (height T.row z ⬝ᵥ f)*d) (hL : (height T.row z ⬝ᵥ f)*d ≤ L)
    (hB : Budget T b c u) (hc : Clear T a R u (widthMap H x) z)
    (hc' : Clear T a (reserve k R) u (widthMap H x) z)
    (hS : Safe T a F₁' (C₁*u) (widthMap H x) z)
    (hh : Clear T a (reserve k R) (C₁*u) (widthMap H x) z)
    (hp : Pin H x z f δ) : False := by
  have hv := hc.launch h.gauge hx hz he hf hs h.r_ge (hL.trans h.initial)
  have hv' := hc'.cruise h.gauge hx hz he hf hs h.r_ge (hL.trans h.initial)
  have hd := hv.check.pos
  have hb := zero_lt_one.trans_le h.sched.broad
  have hD := mul_pos hb hd
  let t := c/(b*d)
  have ht : b*d*t = c := mul_div_cancel₀ _ hD.ne'
  have ht' : t*d = c/b := by unfold t; field_simp
  have hT : 1 ≤ R*(t*d) := by
    rw [ht',← mul_div_assoc,le_div_iff₀ hb,one_mul]
    exact h.high
  have h₀ : d ≤ wallRate T*u := by
    rw [hs]
    exact (le_add_of_nonneg_right (show 0 ≤ volumeLoss T.row (widthMap H x) f
      (T.row.jump (widthMap H x) ⬝ᵥ f) from measureReal_nonneg)).trans
      (rate_bound he hv.rate hf.2 rfl)
  have h₁ : 1 ≤ t := (one_le_div hD).mpr
    ((lt_div_iff₀' hb).mp (h₀.trans_lt hB.narrow)).le
  have h₂ : 2*(d/δ) ≤ b*d := by
    rw [show 2*(d/δ) = 2/δ*d by ring]
    exact mul_le_mul_of_nonneg_right h.twice hd.le
  have h₃ : wallRate T*u ≤ b*d*t/2 := ht.symm ▸ hB.half
  obtain ⟨q,M,y,i,W,hw⟩ := Cape.run hv' hc'.budget hc'.outlier
    (mul_le_mul_of_nonneg_right h.width hd.le) hT hD h₁ hp h₂
    (by rw [mul_assoc,ht]; exact hB.pay)
    (by rw [Bank.cap,mul_assoc,ht]; exact hB.cap) h₃ (by rw [ht']; exact hB.narrow)
    (le_mul_of_one_le_left hd.le h.sched.broad) hL
  exact h.exclude hv hz hS hh hl hL ht hT h₃ hw

end Surf

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
