module

public import PCoeff.RimeVisit

/-! # Discarding excessive gap costs at every location -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q : Rows (Fin k)} {i j o w : Fin k}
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

open Dusk
variable {D b₁ : ℝ}

open Plume
variable {P : Plan k} {η K : ℝ} {F : ℝ → Set (Joint k)}


namespace Rime
variable {N₀ : ℕ}




def narrow (p : Rows (Fin k)) (E J : List (Arrow (Fin k))) (N₀ : ℕ) (u : ℝ) :=
  ⋃ h : Site p, visit h E J N₀ u

theorem narrow_limit (K : Return.Cut p E J) (hs : Standard p) (hc : Clean (E++J))
    (hk : 3 ≤ k) (hf : Solitary p) (N₀ : ℕ) :
    Tendsto (massRatio p E J (narrow p E J N₀)) (𝓝[>] 0) (𝓝 0) := by
  have := law_one K hs
  let _ := Fintype.ofFinite (Site p)
  have hh := tendsto_finsetSum Finset.univ (fun h (_ : h ∈ (Finset.univ : Finset (Site p))) ↦
    visit_limit h K hs hc hk hf N₀)
  simp only [Finset.sum_const_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
  · filter_upwards [unit_small] with u hu using div_nonneg measureReal_nonneg (scale_pos k hu).le
  filter_upwards [unit_small] with u hu
  unfold massRatio narrow
  rw [← Finset.sum_div]
  exact div_le_div_of_nonneg_right (measureReal_iUnion_fintype_le _) (scale_pos k hu).le



end Rime
end Gate
end Strand
end Hinge
end Prism
end PMix.Fixed
