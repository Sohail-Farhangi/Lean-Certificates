module

public import PCoeff.TapeClearLimits
public import PCoeff.LevelUp

/-! # Passing up to the endpoint of the mixing inequalities -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Return
open PMix.Rauzy Pressure Matrix Finset Real
open scoped Matrix
variable {k N n m : ℕ} {r p : Rows (Fin k)} {A J l v : List (Arrow (Fin k))}

variable (C : Cut r A J)

open Radial Radial.Upper PMix.SectionMap
variable {x y z : Space k}

open PMix.Tree PMix.Tree.Branches
variable {a δ c : ℝ}

variable (M : Margin r A J a)

open Suspend PMix.Marker
variable (hs : Standard r) (hc : Clean (A++J))

open Tape
variable {ξ ζ : Tape.Path (Gaps r A J)} {s t : ℤ}

open Radial.Plant Beds
variable {a₀ : ℝ} {Y Z : ℤ → Bundle (Gaps r A J)} (H : Detector r A J)


theorem pm_left {T : ℝ → ℝ} (ha : 0 < a₀)
    (h : ∀ b ∈ Set.Ioo (0:ℝ) a₀, PM T b) : PM T a₀ := by
  intro U V hu hv
  have ht : Tendsto (fun t : ℝ ↦ t * μ.real U * μ.real V) (𝓝[<] a₀)
      (𝓝 (a₀ * μ.real U * μ.real V)) :=
    ((tendsto_id.mono_left nhdsWithin_le_nhds).mul_const _).mul_const _
  exact le_of_tendsto ht (Filter.mem_of_superset (Ioo_mem_nhdsLT ha)
    (fun b hb ↦ h b hb U V hu hv))

theorem safe_down {b : ℝ} (hb : b < a₀) :
    Plant.safe (window C hs (test r A J) a₀) ⊆ Plant.safe (window C hs (test r A J) b) := by
  intro w hw ξ i hi j hj h
  obtain ⟨f,hf⟩ := h
  exact hw ξ i hi j hj ⟨f,(wins_up C hs (future_base C _ _) (past_source C hs _ _) hf hb).1⟩

end Return

end PMix.Fixed
