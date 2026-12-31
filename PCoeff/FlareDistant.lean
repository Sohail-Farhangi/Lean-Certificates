module

public import PCoeff.FlareReady

/-! # Vanishing products for every bounded ratio to an encounter -/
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


def Distant (T : Shining π) (X z : Space k) (u v K δ : ℝ) :=
  ∀ {H : Block T.row T.L T.R 1} {x f g}, widthMap H x = X →
    x ∈ slice T.R → Entrance T X z → Wins H u x z f →
    δ ≤ |T.row.jump X ⬝ᵥ f| * (height T.row z ⬝ᵥ f) →
    Encounter T H x z g v → K*g < |T.row.jump X ⬝ᵥ f|

theorem distant (h : Gauge T a K) (hL : 0 < L) (hD : 0 < D) (hδ : 0 < δ) :
    ∀ᶠ r in usual T, Distant T r.2.1 r.2.2 r.1 (D*r.1) L δ := by
  let C := 1+(L+1)*D
  have hC : 0 < C := by unfold C; positivity
  have hp : 0 < L*(L+1) := by positivity
  obtain ⟨b,hb,hb'⟩ := exists_between (div_pos hδ hp)
  have hi : Tendsto (fun u : ℝ ↦ u) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hh : Tendsto (fun u : ℝ ↦ wallRate T*u) (𝓝[>] 0) (𝓝 0) := by
    simpa using hi.const_mul (wallRate T)
  filter_upwards [shield h hC hD,ready h hD hb,Swell.first unit_small T,
    Swell.first (hh.eventually (gt_mem_nhds T.small)) T,
    Swell.first ((dilate hC).eventually (unit_small.and
      (hh.eventually (gt_mem_nhds (Ember.positive T))))) T]
  rintro ⟨u,X,z⟩ hc hr hu hu' ⟨hu₁,hu₂⟩ H x f g rfl hx he hf ht hg
  by_contra! hn
  obtain ⟨hg₀,hg₁,v,hv,hg',hp',hv'⟩ := hr rfl he hg
  have hw := rate_bound he hu.1.le hf.2 rfl
  have hm := (le_add_of_nonneg_right (show 0 ≤ volumeLoss T.row (widthMap H x) f
    (T.row.jump (widthMap H x) ⬝ᵥ f) from measureReal_nonneg)).trans (hw.trans hu'.le)
  have ha := (hc rfl hx he hg).product h.symmetry h.solitary he hx hf hu₂ hv rfl hg' hg₀
    hn hL.le hm hg₁ hp' hu.1.le (mul_pos hD hu.1).le
    (by change u + (L+1)*(D*u) ≤ C*u; unfold C; exact le_of_eq (by ring)) hu₁.2
  exact ((lt_div_iff₀' hp).mp hb').not_ge
    ((ht.trans ha).trans (mul_le_mul_of_nonneg_left hv' hp.le))

end Flare

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
