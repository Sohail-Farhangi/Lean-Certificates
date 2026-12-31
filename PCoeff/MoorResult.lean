module

public import PCoeff.MoorApply

/-! # All two-terminal comparisons with controlled exterior areas -/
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

def facingHits (T : Shining π) (R u : ℝ) :=
  {a : Space k × Space k | a.1 ∈ slice T.R ∧ a.2 ∈ inlet T.row T.L ∧
    ∃ f, Above T.row a.1 a.2 f (1-u) ∧ T.row.jump a.1 ⬝ᵥ f ≠ 0 ∧
    ∃ q, ∃ D : Port T.row T.L T.R q, a.1 ∈ raw (marked T.L T.R D.gap.val) ∧
    ∃ y, Widths D.start a.1 y ∧ ∃ i j,
      Facing q y (undo D.start a.2) i j |T.row.jump a.1 ⬝ᵥ f| R u}

theorem facing_cover (hk : 4 ≤ k) (ht : Peak.Symmetric T) (hr : Solitary T.row)
    (hu : 0 < u) (hg : Gently T.toChanneled u) :
    facingHits T R u ≤ᵐ[pairedLaw T.row T.L T.R]
      census (scheme T.row) T.L T.R (envelope T (roller k R)) u := by
  filter_upwards [law_separated T.cut T.standard,RankBand.law_independent T.cut]
  rintro ⟨x,z⟩ h₀ h₁ ⟨hx,hz,f,hf,hd,q,D,hg',y,hw,i,j,hh⟩
  have he : Entrance T x z := ⟨hx,inlet_source hz,h₀,h₁⟩
  obtain ⟨W,hn,hl,hm⟩ := hh.short hk ht hr he hz hg hu hf hw D.left rfl (abs_pos.mpr hd)
  have hc := undo_cone D.left T.standard.1 (source_base T.cut T.standard he.tall).1
  have hA := area_normal T.cut T.standard hx he.tall
  rw [(D.left.width_iff.mp hw).2,transport_area D.left T.standard.1] at hA
  exact Tight.capture D hg' hw hn hl (hh.tight (D.left.valid T.standard.1)
    (D.left.width_iff.mp hw).1 (he.ahead D.left) hc (abs_pos.mpr hd) hu hA.1 hA.2 hm)

theorem facing_negligible (hk : 4 ≤ k) (ht : Peak.Symmetric T) (hr : Solitary T.row) (R : ℝ) :
    Tendsto (fun u ↦ (pairedLaw T.row T.L T.R).real (facingHits T R u) / scale k u)
      (𝓝[>] 0) (𝓝 0) := by
  have := law_one T.cut T.standard
  have hh : 0 < envelope T (roller k R) :=
    zero_lt_two.trans_le ((roller_two k R).trans (le_max_left ..))
  have h' := census_negligible (scheme T.row) T.cut T.standard T.clean hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h' ?_ ?_
  · filter_upwards [unit_small] with u hu using div_nonneg measureReal_nonneg (scale_pos k hu).le
  filter_upwards [unit_small,gently T.toChanneled] with u hu hg
  have he := ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono_ae (facing_cover (R:=R) hk ht hr hu.1 hg))
  exact div_le_div_of_nonneg_right he (scale_pos k hu).le

end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
