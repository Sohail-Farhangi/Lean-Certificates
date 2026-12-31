module

public import PCoeff.GateSeries
public import PCoeff.GateFirst

/-! # The cost of truncating a regular signal is of polynomial order -/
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


def lowerVol (δ Q u : ℝ) :=
  volume (Dock.region h.chart.val (h.lower δ Q u) (readWidth h.w))

def FullSignal := ∀ δ Q, 0 < δ → 0 < Q →
  Tendsto (fun u ↦ (h.lowerVol δ Q u).toReal / scale k u) (𝓝[>] 0) (𝓝 h.coeff)

def factor (k : ℕ) (ρ : ℝ) := (k:ℝ)/ρ

theorem priced (K : Return.Cut p E J) (hs : Standard p) (hc : Clean (E++J))
    (hk : 3 ≤ k) (hu : u ∈ Ioo (0:ℝ) 1) (hρ : 0 < ρ)
    (hM : Exponential p E J ρ) (hT : 1 ≤ factor k ρ * Hinge.size u)
    (hδ : exp 1 * δ ≤ (Speed.length E)⁻¹) :
    (h.lowerVol δ (factor k ρ) u).toReal / (normalizer p E J).toReal ≤
      (pairedLaw p E J).real (h.pool E J δ (factor k ρ) u) + 2 * u^k * expMass p E J ρ := by
  have := law_one K hs
  have ht := h.series K hs hk hu hρ hM hT hδ
  rw [show factor k ρ * Hinge.size u = Hinge.cut k ρ u by
    unfold factor Hinge.cut offset; ring,cut_rate hρ hu.1] at ht
  have hm := mass_nn K ρ
  have hn := ENNReal.toReal_pos_iff.mpr (norm_good K hs)
  have hi := hu.1
  have he := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨measure_ne_top _ _,ENNReal.ofReal_ne_top⟩) ht
  rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by positivity)] at he
  rw [lowerVol,kac K hs hc h.chart.property (h.event_lower ..) (read_gauge ..),
    ENNReal.toReal_mul,mul_div_cancel_left₀ _ hn.ne']
  exact he


end Site

end Gate


end Strand

end Hinge

end Prism
end PMix.Fixed
