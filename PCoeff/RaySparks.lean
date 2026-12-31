module

public import PCoeff.RaySum
public import PCoeff.RayAsymptotic

/-! # Summation of the disjoint part of the fan return event -/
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
open Mosaic Thread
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

open Anchor
variable {E J : List (Arrow (Fin k))} {ρ : ℝ}


def sparks (p : Rows (Fin k)) (E J : List (Arrow (Fin k))) (δ Q u : ℝ) :=
  ⋃ h : Anchor p, h.pool E J δ Q u

theorem sparks_subset (K : Return.Cut p E J) (hs : Standard p) (hr : Solitary p)
    (he : ∀ x ∈ slice J, ∀ o, b ≤ x o) (hδ : 0 < δ) (h₁ : δ ≤ b)
    (h₂ : δ < b * (Speed.length E)⁻¹ ^ 2) (Q u : ℝ) :
    sparks p E J δ Q u ⊆ observed (test p E J) u ∩ flashes p E J u := by
  refine Set.subset_inter (Set.iUnion_subset fun h ↦ Set.iUnion_subset fun D ↦ ?_)
    (Set.iUnion_mono fun h ↦ h.pool_sub E J δ Q u)
  rintro ⟨x,z⟩ hd
  exact h.detects D K hs hr he hδ h₁ h₂ hd.2.1.1 hd.2.1.2 hd.1

theorem sparks_limit (K : Return.Cut p E J) (hs : Standard p) (hc : Clean (E++J))
    (hk : 3 ≤ k) (hρ : 0 < ρ) (hM : Exponential p E J ρ)
    (hp : 0 < δ) (hδ : Real.exp 1 * δ ≤ collar k * (Speed.length E)⁻¹) :
    Tendsto (fun u ↦ (pairedLaw p E J).real (sparks p E J δ (factor k ρ) u) / scale k u)
      (𝓝[>] 0) (𝓝 (coefficient p E J)) := by
  have := law_one K hs
  let _ := Fintype.ofFinite (Anchor p)
  rw [coefficient,tsum_fintype]
  refine (tendsto_finsetSum Finset.univ (fun h _ ↦
    h.limit_pool K hs hc hk hρ hM hp hδ)).congr' ?_
  filter_upwards [unit_small] with u hu
  rw [sparks,measureReal_iUnion_fintype (pools_disjoint K hs hk hu δ (factor k ρ))
    (fun h ↦ h.pool_meas K hs _ _ _),Finset.sum_div]

end Strand

end Hinge

end Prism
end PMix.Fixed
