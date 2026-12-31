module

public import PCoeff.GateCharge
public import PCoeff.RayPolynomial

/-! # Squeezing the mass of truncated visits at one site -/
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

namespace Site
variable (h : Site p)

variable {D : Port p E J h.chart.val}



variable {ρ T : ℝ}
open Real


theorem pool_sub (E J : List (Arrow (Fin k))) (δ Q u : ℝ) :
    h.pool E J δ Q u ⊆ h.seen E J u := by
  apply Set.iUnion_mono
  intro D y hy
  exact ⟨hy.1.1,h.lower_sub _ _ _ hy.1.2⟩

theorem limit_pool (K : Return.Cut p E J) (hs : Standard p) (hc : Clean (E++J))
    (hk : 3 ≤ k) (hf : Solitary p) (hlw : h.FullSignal) (hρ : 0 < ρ) (hM : Exponential p E J ρ)
    (hp : 0 < δ) (hδ : exp 1 * δ ≤ (Speed.length E)⁻¹) :
    Tendsto (fun u ↦ (pairedLaw p E J).real (h.pool E J δ (factor k ρ) u) / scale k u)
      (𝓝[>] 0) (𝓝 (h.coeff / (normalizer p E J).toReal)) := by
  have := law_one K hs
  have he : 0 < factor k ρ := div_pos (zero_lt_one.trans K.large) hρ
  have ht := size_top.const_mul_atTop he
  have hl := ((hlw _ _ hp he).div_const (normalizer p E J).toReal).sub
    (Anchor.polynomial (k:=k) (by omega) (expMass p E J ρ))
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl
    ((h.cost_limit hs hk hf).div_const (normalizer p E J).toReal) ?_ ?_
  · filter_upwards [unit_small,ht.eventually (eventually_ge_atTop 1)] with u hu hh
    rw [div_right_comm,← sub_div]
    exact div_le_div_of_nonneg_right (sub_le_iff_le_add.mpr (h.priced K hs hc hk hu hρ hM hh hδ))
      (scale_pos k hu).le
  filter_upwards [unit_small] with u hu
  rw [div_right_comm _ (scale k u) (normalizer p E J).toReal]
  exact div_le_div_of_nonneg_right
    ((measureReal_mono (h.pool_sub E J δ (factor k ρ) u)).trans (h.charged K hs hc hk hf hu))
    (scale_pos k hu).le


end Site

end Gate


end Strand

end Hinge

end Prism
end PMix.Fixed
