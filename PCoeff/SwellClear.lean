module

public import PCoeff.SwellSafe

/-! # Uniform exclusions for the broad-column reduction -/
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
namespace Swell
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


structure Clear (T : Shining π) (a R u : ℝ) (y z : Space k) : Prop where
  gentle : Gently T.toChanneled u
  unit : u ∈ Ioo (0:ℝ) 1
  wall : 2*R*(wallRate T*u) < 1
  eps : R*(wallRate T*u) < T.eps
  ready : Helm.Ready T a R u
  outside : (y,z) ∉ Bay.cover T R u
  outlier : (y,z) ∉ rare T (floorAt R) (fare R) u

theorem Gauge.clear (h : Gauge T a K) (hc : 0 < C₁) (hR : 0 < R) :
    ∀ᶠ r in usual T, Clear T a R (C₁*r.1) r.2.1 r.2.2 := by
  have ht : Small T (Bay.cover T R) := Bay.negligible h.size h.symmetry h.solitary R
  have hr : Small T (rare T (floorAt R) (fare R)) :=
    rare_limit h.size h.solitary (floorAt_pos hR) (fare_pos _)
  have hf := (dilate (fare_pos R)).eventually h.test
  have hz : Tendsto (fun u : ℝ ↦ R*(wallRate T*u)) (𝓝[>] 0) (𝓝 0) := by
    have hh : Tendsto (fun u : ℝ ↦ u) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (hh.const_mul (wallRate T)).const_mul R
  have hm := hz.eventually (gt_mem_nhds (lt_min (by norm_num : (0:ℝ) < 1/2) T.small))
  filter_upwards [h.check hc,exclude ht hc,exclude hr hc,first ((dilate hc).eventually
    (hf.and hm)) T] with r h₀ h₁ h₂ h₃
  obtain ⟨hh,he⟩ := lt_min_iff.mp h₃.2
  exact ⟨h₀.1.1,h₀.2,by linarith only [hh],he,h₃.1,h₁,h₂⟩

end Swell

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
