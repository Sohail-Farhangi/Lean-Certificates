module

public import PCoeff.GatePoolLimit
public import PCoeff.GateDetect

/-! # The aggregate truncated lower event and its asymptotic mass -/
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


open Site
variable {ρ : ℝ}

def windows (p : Rows (Fin k)) (E J : List (Arrow (Fin k))) (δ Q u : ℝ) :=
  ⋃ h : Site p, h.pool E J δ Q u

theorem windows_le (hk : 4 ≤ k) (ht : Peak.Symmetric T) (hr : Solitary T.row)
    (hδ : 0 < δ) (h₁ : δ ≤ T.eps) (h₂ : δ < T.eps * (Speed.length T.L)⁻¹ ^ 2)
    (Q u : ℝ) :
    (pairedLaw T.row T.L T.R).real (windows T.row T.L T.R δ Q u) ≤ bulk (test T.row T.L T.R) u := by
  have := law_one T.cut T.standard
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [law_separated T.cut T.standard,RankBand.law_independent T.cut]
  rintro ⟨x,z⟩ hs hi ha
  obtain ⟨h,hh⟩ := mem_iUnion.mp ha
  obtain ⟨D,hd⟩ := mem_iUnion.mp hh
  obtain ⟨hv,⟨hx,hz⟩,_⟩ := hd
  exact detects h D hk ht hr hδ h₁ h₂ ⟨hx,inlet_source hz,hs,hi⟩ hz
    ⟨hv.1,h.lower_sub _ _ _ hv.2⟩ hv.2.2.1.2.1

theorem windows_limit (K : Return.Cut p E J) (hs : Standard p) (hc : Clean (E++J))
    (hk : 3 ≤ k) (hf : Solitary p) (hl : ∀ g : Site p, g.FullSignal) (hρ : 0 < ρ) (hM : Exponential p E J ρ)
    (hp : 0 < δ) (hδ : Real.exp 1 * δ ≤ (Speed.length E)⁻¹) :
    Tendsto (fun u ↦ (pairedLaw p E J).real (windows p E J δ (factor k ρ) u) / scale k u)
      (𝓝[>] 0) (𝓝 (coefficient p E J)) := by
  have := law_one K hs
  let _ := Fintype.ofFinite (Site p)
  rw [coefficient,tsum_fintype]
  refine (tendsto_finsetSum Finset.univ (fun h _ ↦
    h.limit_pool K hs hc hk hf (hl h) hρ hM hp hδ)).congr' ?_
  filter_upwards [unit_small] with u hu
  rw [windows,measureReal_iUnion_fintype (pools_disjoint K hs hk hu δ (factor k ρ))
    (fun h ↦ h.pool_meas K hs _ _ _),Finset.sum_div]


end Gate


end Strand

end Hinge

end Prism
end PMix.Fixed
