module

public import PCoeff.WalnutNoPivot
public import PCoeff.JuniperConfine
public import PCoeff.AshOpens
public import PCoeff.FlintGoal

/-! # Vanishing of the pinned residue in a symmetric solitary chart -/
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


theorem pins (hk : 4 ≤ k) (ht : Peak.Symmetric T) (hr : Solitary T.row) :
    Gate.NegligiblePins T := by
  intro δ hδ
  obtain ⟨a,K,hg⟩ := Swell.gauge hk ht hr
  obtain ⟨b,hb⟩ := Riding.Ria.uniform_exists T.cut.rp
  let w := scales T δ a b
  obtain ⟨Q,hQ⟩ := exists_gt (max (16*wallRate T)
    (max (8*k*wallRate T) (Riding.Fennel.rate b)))
  rw [max_lt_iff,max_lt_iff] at hQ
  obtain ⟨hQ,hQ₁,hQ₂⟩ := hQ
  have hQ₀ : 0 < Q := by linarith only [wallRate_large T,hQ]
  have he : 12 ≤ w (12*k+3) := (Rowan.ladder _).base _
  have hh : 2*wallRate T < Q := by linarith only [wallRate_large T,hQ]
  have hi : Tendsto (fun u : ℝ ↦ wallRate T*u) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun u : ℝ ↦ u) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using h.const_mul (wallRate T)
  change Swell.Small T (Gate.residue T δ)
  apply Swell.small_iff.mpr
  filter_upwards [Ash.opens hg hδ hh he,Juniper.confine hg hb hQ hQ₂ (scaleBase T δ a b),
    Walnut.cover hg hδ b,Swell.first unit_small T,Swell.first (hi.eventually (gt_mem_nhds T.small)) T]
  rintro ⟨u,X,z⟩ ho hF hC hu hE ⟨hz,H,x,hx,rfl,f,hf,ht',hp⟩
  obtain ⟨hc,h'⟩ := ho rfl hx hz hf hp rfl ht'
  obtain ⟨q,M,y,i,P₀⟩ := Elm.start hc (Rowan.ladder (plan T δ a b)) h'
  have h₀ : 16*(Q*u)⁻¹*(wallRate T*u) < 1 := by
    rw [mul_comm 16,mul_assoc,inv_mul_lt_iff₀ (mul_pos hQ₀ hu.1),mul_one,← mul_assoc]
    exact mul_lt_mul_of_pos_right hQ hu.1
  have h₁ : 8*k*(Q*u)⁻¹*(wallRate T*u) < 1 := by
    rw [mul_comm (8*k:ℝ),mul_assoc,inv_mul_lt_iff₀ (mul_pos hQ₀ hu.1),mul_one,← mul_assoc]
    exact mul_lt_mul_of_pos_right hQ₁ hu.1
  have h₂ : (Q*u)⁻¹*(Riding.Fennel.rate b*u) < 1 := by
    rw [inv_mul_lt_iff₀ (mul_pos hQ₀ hu.1),mul_one]
    exact mul_lt_mul_of_pos_right hQ₂ hu.1
  refine no_pivot P₀ hg.pos hu.1 ?_ ht hb h₂ h₀ h₁ hz hp ht' hC hF
  have h₃ := rate_bound hc.entrance hc.rate hc.win.2 rfl
  exact ((le_add_of_nonneg_right (show 0 ≤ volumeLoss T.row (widthMap H x) f
    (T.row.jump (widthMap H x) ⬝ᵥ f) from measureReal_nonneg)).trans h₃).trans hE.le

end Walnut

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
