module

public import PCoeff.FlareAfford

/-! # Excluding residuals at every encounter up to a fixed enlargement -/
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
namespace Flare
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


def Shield (T : Shining π) (X z : Space k) (u v : ℝ) :=
  ∀ {H : Block T.row T.L T.R 1} {x g}, widthMap H x = X →
    x ∈ slice T.R → Entrance T X z → Encounter T H x z g v → Safe T H x z g u

theorem shield (h : Gauge T a K) (hc : 0 < C₁) (hd : 0 < D) :
    ∀ᶠ r in usual T, Shield T r.2.1 r.2.2 (C₁*r.1) (D*r.1) := by
  obtain ⟨ρ,hρ,hM⟩ := exp_moment T.cut T.standard
  have hk := h.size
  have h₁ : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  obtain ⟨δ,hδ,h₂,_,h₃⟩ := cutoff T.cut (inv_pos.mpr h₁)
  have hs : Small T (strays T.row T.L T.R δ (Site.factor k ρ)) :=
    strays_limit T.cut T.standard T.clean (by omega) h.solitary hρ hM hδ h₃
  have hK : 0 < 1+2*cloudCost k 0 := by unfold cloudCost; simp only [zero_mul]; positivity
  have hh : Small T (fun u ↦ Cavity.cloud T.row T.L T.R ((1+2*cloudCost k 0)*u)) :=
    Cavity.vanished T.cut T.standard T.clean hK
  have hn : Small T (crowded T.row T.L T.R (power k)) :=
    crowded_limit T.cut T.standard T.clean (by omega) h.solitary _
  have ht := (dilate hd).eventually (afford T (div_pos hc hd))
  filter_upwards [Swell.first ht T,Swell.first unit_small T,exclude hs hd,
    exclude hh hd,exclude hn hd]
  rintro ⟨u,X,z⟩ ⟨hu',hL,ha⟩ hu hs₀ h₀ hn₀ H x g rfl hx he hf
  have hk' : k*δ ≤ 1 := by
    calc
      _ ≤ k*(k:ℝ)⁻¹ := mul_le_mul_of_nonneg_left h₂ h₁.le
      _ = 1 := mul_inv_cancel₀ h₁.ne'
  obtain ⟨s,P,rfl,hs',rfl⟩ := hf
  have hm : (widthMap P.block x,z) ∈ s.modest P δ (Site.factor k ρ) (D*u) := by
    by_contra hf
    exact hs₀ (mem_iUnion.mpr ⟨s,mem_iUnion.mpr ⟨P,hs',hf⟩⟩)
  have hr : Roomy s.chart.val s.w (power k) (D*u) (undo P.start (widthMap P.block x)) := by
    by_contra hf
    exact hn₀ (mem_iUnion.mpr ⟨s,mem_iUnion.mpr ⟨P,hs'.1,hs'.2,hf⟩⟩)
  have hy := (P.left.width_iff.mp (P.widths T.cut hs'.1)).1 s.w
  refine paid s P hk h.solitary he hx hu' hL hm hr h₀ hδ hk' rfl
    (mul_nonneg hc.le hu.1.le) ?_
  have hb := ha _ _ hy (power_gap s.layout hr hy)
  simpa only [← mul_assoc,div_mul_cancel₀ C₁ hd.ne'] using hb

end Flare

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
