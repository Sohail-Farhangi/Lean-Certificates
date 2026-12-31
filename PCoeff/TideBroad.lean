module

public import PCoeff.TideVisit

/-! # Return probability of visits with a positive two-column margin -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed



namespace RankBand
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
open scoped Matrix
variable {k n m l : ℕ} {p : Rows (Fin k)} {x z f : Fin k → ℝ} {i j : Fin k}
  {a b c d r s t u v y : ℝ} {T : ℝ → ℝ} {U V : List (Fin k)}

open Prism.Hinge Prism.Hinge.Strand
variable {G : Set ℝ} {A : List (Fin k)}

variable {q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {y X v τ : Fin k → ℝ} {K : ℝ}


namespace Tide
open Prism

open Harbor Traverse Traverse.Region
variable {M N : ℕ} {S : Set ℝ}

open Dock Return PMix.Marker Radial
variable {R : ℝ} {E J : List (Arrow (Fin k))} {H : Block p E J 1}


def Broad (p : Rows (Fin k)) (E J : List (Arrow (Fin k))) (R u : ℝ) :=
  {a : Space k × Space k | a.2 ∈ cone p ∧
    ∃ q, ∃ D : Port p E J q, a.1 ∈ raw (marked E J D.gap.val) ∧
    ∃ y, Widths D.start a.1 y ∧ ∃ (f : Space k) (s K : ℝ),
      (∀ i, height p a.2 i ≤ K) ∧ 0 ≤ K ∧ MarginPairs y |s| R ∧
      rim p a.1 f s ≤ |s| ∧ K * volumeLoss p a.1 f s ≤ u * (height p a.2 ⬝ᵥ a.1)}

theorem broad_cover (hp : p.Valid) (hk : 2 ≤ k) (hr : 0 < R) (o : Fin k) (u : ℝ) :
    Broad p E J R u ⊆ dew p E J o (2*R) u := by
  rintro ⟨x,z⟩ ⟨hc,q,D,ht,y,hw,f,s,K,hb,hK,hm,hg,hd⟩
  exact visit D hp hk hr ht hw hc hb hK hm hg hd o

theorem broad_negligible (C : Cut p E J) (hs : Standard p) (hc : Clean (E++J))
    (hk : 3 ≤ k) (hr : 0 < R) (hz : ∀ i, 0 < height p z i) :
    Tendsto (fun u ↦ (pairedLaw p E J).real (Broad p E J R u) / scale k u)
      (𝓝[>] 0) (𝓝 0) := by
  let o : Fin k := ⟨0,by omega⟩
  obtain ⟨K,hK,h⟩ := dew_bound C hs hc hk (mul_pos two_pos hr) o hz
  refine decay _ _ (norm_good C hs) hK ?_
  intro u hu
  exact (mul_le_mul_of_nonneg_left (measure_mono (broad_cover hs.1 (by omega) hr o u))
    bot_le).trans (h u hu)


end Tide
end RankBand
end PMix.Fixed
