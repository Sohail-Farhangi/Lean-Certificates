module

public import PCoeff.WalnutBarred

/-! # Budget for arbitrary earlier labels at the narrow width -/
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
namespace Walnut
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

open Cairn Traverse.Bank.Trove
variable {b₂ b₃ : ℝ}

variable {B₀ Q₀ U₀ A₂ E₂ : ℝ}

open Riding.Glen
variable {r₁ : Rows (Fin k)}

open Riding.Alto

open Birch

open Beech Riding.Ria

open Poplar Riding.Dike

open Elm Ash
variable {wn : ℕ → ℝ}

open Yew Rowan
variable {L₀ L₁ L₂ : ℝ}

open Pine
variable {p₁ : Rows (Fin k)} {v₁ : Space k} {H₀ : ℝ}


open Juniper

open Acorn Hazel Maple
variable {P₀ : ℝ} {A₃ E₃ H₃ S₃ : ℝ}

namespace Ground
variable (Z : Ground T H x z f d R u b N₀ D t r J Y j σ)
include Z

theorem budget (h : Walk T.row M q) (hw : Widths M (widthMap H x) y)
    (hM : M <+: J) (hlen : M.length < J.length) (m : Fin k) :
    min (y m) D * height q (undo M z) m ≤ ceilingArea k b N₀*(wallRate T*u) := by
  have ht := zero_lt_one.trans_le Z.tall
  have hh := mul_pos ht Z.pos
  have hE : 0 < wallRate T*u := by linarith only [hh,Z.form]
  have hv := Z.survey.entrance.ahead h
  have hc := ceiling_one k b N₀
  by_cases hm : D < y m
  · rw [min_eq_right hm.le]
    have hn := Z.guard hM h hw
    have ha : 4*ceilingCost k b N₀ ≤ ceilingArea k b N₀ := le_max_left ..
    refine (mul_le_mul_of_nonneg_left (hn.2 m hm) Z.pos.le).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ha hE.le)
    unfold ceilingCost
    linarith only [congrArg (fun a : ℝ ↦ Willow.capK k (due k b N₀)*a) Z.form]
  rw [min_eq_left (le_of_not_gt hm)]
  have h₁ : Bank.Trove.Guard D (ceilingCost k b N₀*t) T.row M (widthMap H x) z :=
    fun _ _ _ hp ↦ Z.guard (hp.trans hM)
  have h₂ := Juniper.reserve Z.survey.entrance h hw h₁ Z.pos
    (one_le_mul_of_one_le_of_one_le hc Z.tall) (mul_nonneg (bill_pos k b N₀) hE.le)
  rcases h₂ with h₂|⟨w,hw⟩
  · have h₃ := (h.width_iff.mp hw).1
    have h₄ := Finset.single_le_sum (f:=fun i ↦
      if y i ≤ D then y i*height q (undo M z) i else 0)
      (fun i (_ : i ∈ Finset.univ) ↦ ite_nonneg (mul_nonneg (h₃ i).le (hv i).le) le_rfl)
      (Finset.mem_univ m)
    rw [ite_eq_left (le_of_not_gt hm)] at h₄
    refine (h₄.trans h₂.le).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) hE.le)
    linarith only [congrArg (fun a : ℝ ↦ Bank.costFactor k*ceilingCost k b N₀*a) Z.form]
  exact (Z.barred hM hlen w hw).elim

end Ground

end Walnut

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
