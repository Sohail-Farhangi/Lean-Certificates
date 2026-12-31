module

public import PCoeff.ReefHot

/-! # Simultaneous avoidance at all cuts -/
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


def Cold (T : Shining π) (x z f : Space k) (R u : ℝ) :=
  let d := |T.row.jump x ⬝ᵥ f|
  ∀ q (D : Port T.row T.L T.R q), x ∈ raw (marked T.L T.R D.gap.val) →
    ∀ y, Widths D.start x y → ∀ t, WindowCost q y (undo D.start z) d t R (wallRate T*u) →
    ∀ i j, ¬ Hot q y (undo D.start z) i j d R

def coldPart (T : Shining π) (a R u : ℝ) :=
  {y : Space k × Space k | y.2 ∈ inlet T.row T.L ∧
    ∃ H : Block T.row T.L T.R 1, ∃ x ∈ slice T.R, widthMap H x = y.1 ∧
    ∃ f, Wins H u x y.2 f ∧ a ≤ |T.row.jump y.1 ⬝ᵥ f| * (height T.row y.2 ⬝ᵥ f) ∧
      Pin H x y.2 f a ∧ Unseen T y.1 y.2 f R u ∧ Cold T y.1 y.2 f R u}

theorem cold_cover (hk : 4 ≤ k) (ht : Peak.Symmetric T) (hr : Solitary T.row) (ha : 0 < a)
    (hR : 0 ≤ R) (hu : u ∈ Ioc (0:ℝ) 1) (hg : Gently T.toChanneled u)
    (hb : 2*R*wallRate T*u < 1) :
    residue T a u ≤ᵐ[pairedLaw T.row T.L T.R]
      coldPart T a R u ∪ cover T R u := by
  filter_upwards [law_separated T.cut T.standard,RankBand.law_independent T.cut]
  rintro ⟨y,z⟩ h₀ h₁ ⟨hz,H,x,hx,hy,f,hf,hl,hp⟩
  change widthMap H x = y at hy
  subst y
  have he : Entrance T (widthMap H x) z :=
    ⟨(width_apply T.cut H hx).1,inlet_source hz,h₀,h₁⟩
  have hd : 0 < |T.row.jump (widthMap H x) ⬝ᵥ f| := by
    by_contra! h
    have hz' := le_antisymm h (abs_nonneg _)
    rw [hz',zero_mul] at hl
    exact ha.not_ge hl
  exact or_iff_not_imp_right.mpr fun hn ↦ ⟨hz,H,x,hx,rfl,f,hf,hl,hp,
    unseen hk ht hr he hz hg hu hf.2 hd hR hb hn,
    fun _ D hD _ hw _ hw' _ _ hh ↦ hn (hot_capture hk ht hr he hz hg hu hf.2 D hD hw
      rfl hd hR hb hw' hh)⟩

def ColdTail (T : Shining π) :=
  ∀ a : ℝ, 0 < a → ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 2 ≤ R ∧ 2/a ≤ R ∧
    ∀ᶠ u in 𝓝[>] (0:ℝ), massRatio T.row T.L T.R (coldPart T a R) u ≤ ε

theorem cold_sum (hk : 4 ≤ k) (ht : Peak.Symmetric T) (hr : Solitary T.row) (ha : 0 < a)
    (hR : 2 ≤ R) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), massRatio T.row T.L T.R (residue T a) u ≤
      massRatio T.row T.L T.R (coldPart T a R) u +
      (pairedLaw T.row T.L T.R).real (cover T R u) / scale k u := by
  have := law_one T.cut T.standard
  have hh : Tendsto (fun u : ℝ ↦ 2*R*wallRate T*u) (𝓝[>] 0) (𝓝 0) := by
    have hz : Tendsto (fun u : ℝ ↦ u) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using hz.const_mul (2*R*wallRate T)
  filter_upwards [unit_small,gently T.toChanneled,hh.eventually (gt_mem_nhds zero_lt_one)]
    with u hu hg hb
  have he := ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono_ae (cold_cover hk ht hr ha (zero_le_two.trans hR) ⟨hu.1,hu.2.le⟩ hg hb))
  unfold massRatio
  rw [← add_div]
  exact div_le_div_of_nonneg_right (he.trans (measureReal_union_le _ _)) (scale_pos k hu).le


end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
