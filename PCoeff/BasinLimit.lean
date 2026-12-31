module

public import PCoeff.BasinCover
public import PCoeff.FlowReturn

/-! # The bounded two-wide part contributes no leading term -/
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


def slenderHits (T : Shining π) (R u : ℝ) :=
  {a : Space k × Space k | a.1 ∈ slice T.R ∧ a.2 ∈ inlet T.row T.L ∧
    ∃ f, Above T.row a.1 a.2 f (1-u) ∧ T.row.jump a.1 ⬝ᵥ f ≠ 0 ∧
    ∃ q, ∃ D : Port T.row T.L T.R q, a.1 ∈ raw (marked T.L T.R D.gap.val) ∧
    ∃ y, Widths D.start a.1 y ∧ ∃ i j,
      Slender y (undo D.start a.2) i j |T.row.jump a.1 ⬝ᵥ f| R u}

theorem slender_cover (hk : 4 ≤ k) (ht : Peak.Symmetric T) (hr : Solitary T.row)
    (hR : 0 ≤ R) (hu : 0 < u) (hg : Gently T.toChanneled u) (hK : 2*k*R*u ≤ 1) :
    slenderHits T R u ≤ᵐ[pairedLaw T.row T.L T.R]
      Basin.briefHits T.row T.L T.R (envelope T R) u := by
  filter_upwards [law_separated T.cut T.standard,RankBand.law_independent T.cut]
  rintro ⟨x,z⟩ h₀ h₁ ⟨hx,hz,f,hf,hd,q,D,hg',y,hw,i,j,hh⟩
  have he : Entrance T x z := ⟨hx,inlet_source hz,h₀,h₁⟩
  exact Slender.capture hk ht hr he hz hg hu hf D hg' hw rfl (abs_pos.mpr hd) hR hK hh

theorem slender_negligible (hk : 4 ≤ k) (ht : Peak.Symmetric T) (hr : Solitary T.row)
    (hR : 0 ≤ R) :
    Tendsto (fun u ↦ (pairedLaw T.row T.L T.R).real (slenderHits T R u) / scale k u)
      (𝓝[>] 0) (𝓝 0) := by
  have := law_one T.cut T.standard
  have hh : Tendsto (fun u : ℝ ↦ 2*k*R*u) (𝓝[>] 0) (𝓝 0) := by
    have hz : Tendsto (fun u : ℝ ↦ u) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using hz.const_mul (2*k*R)
  have h' := Basin.brief_negligible T.cut T.standard T.clean (hR.trans (le_max_left R
    (R * max R (wallRate T) * Speed.length T.L)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h' ?_ ?_
  · filter_upwards [unit_small] with u hu using div_nonneg measureReal_nonneg (scale_pos k hu).le
  filter_upwards [unit_small,gently T.toChanneled,hh.eventually (gt_mem_nhds zero_lt_one)]
    with u hu hg hd
  have he := ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono_ae (slender_cover hk ht hr hR hu.1 hg hd.le))
  exact div_le_div_of_nonneg_right he (scale_pos k hu).le

end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
