module

public import PCoeff.JuniperShort

/-! # Eventual exclusion of large gaps for any prescribed scale ladder -/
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
namespace Juniper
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



def confined (T : Shining π) (Q : ℝ) (wn : ℕ → ℝ) (u : ℝ) (X z : Space k) :=
  ∀ {H : Block T.row T.L T.R 1} {x f : Space k}, X = widthMap H x →
    z ∈ inlet T.row T.L → ∀ {d q M y i}, Pivot T H x z f d (Q*u)⁻¹ u wn q M y i →
    |q.jump y i| ≤ (4*Elm.prior wn (level q y (height q (undo M z)) i d (Q*u)⁻¹)+1)*d

theorem confine (hg : Gauge T a K) (hb : Riding.Ria.uniform (product ℝ T.R) b)
    (hQ : 16*wallRate T < Q) (hQ' : Riding.Fennel.rate b < Q)
    (hl : toll₀ k b ≤ wn 0) :
    ∀ᶠ r in usual T, confined T Q wn r.1 r.2.1 r.2.2 := by
  let D := max (max 32 (16*Q)) (max (2*wallRate T) (expense k b*wallRate T))
  have h₀ : 32 ≤ D := (le_max_left ..).trans (le_max_left ..)
  have h₁ : 16*Q ≤ D := (le_max_right ..).trans (le_max_left ..)
  have h₂ : 2*wallRate T ≤ D := (le_max_left ..).trans (le_max_right ..)
  have h₃ : expense k b*wallRate T ≤ D := (le_max_right ..).trans (le_max_right ..)
  have hQ₀ : 0 < Q := by linarith only [wallRate_large T,hQ]
  have hi : Tendsto (fun u : ℝ ↦ wallRate T*u) (𝓝[>] 0) (𝓝 0) := by
    have hh : Tendsto (fun u : ℝ ↦ u) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using hh.const_mul (wallRate T)
  filter_upwards [Elm.leaks hg hb hQ₀ hQ' h₀ h₁ (wn (12*k+3)),
    Swell.first unit_small T,Swell.first (hi.eventually (gt_mem_nhds T.small)) T]
  rintro ⟨u,X,z⟩ hL hU hE H x f rfl hz d q M y i P₀
  have hc := P₀.survey
  have h₄ : 16*(Q*u)⁻¹*(wallRate T*u) < 1 := by
    rw [mul_comm 16,mul_assoc,inv_mul_lt_iff₀ (mul_pos hQ₀ hU.1),mul_one,← mul_assoc]
    exact mul_lt_mul_of_pos_right hQ hU.1
  have hd : d ≤ T.eps := by
    rw [hc.shift]
    have hr := rate_bound hc.entrance hc.rate hc.win.2 rfl
    exact ((le_add_of_nonneg_right (show 0 ≤ volumeLoss T.row (widthMap H x) f
      (T.row.jump (widthMap H x) ⬝ᵥ f) from measureReal_nonneg)).trans hr).trans hE.le
  exact short P₀ hd hz hb h₄ hl hL h₂ h₃

end Juniper

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
