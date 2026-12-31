module

public import PCoeff.CutCrossing
public import PCoeff.LoftMirror

/-! # Negligibility of hits with a bounded-width visit under the static quadratic criterion -/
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

open Dock Return PMix.Marker Radial
variable {R : ℝ} {E J : List (Arrow (Fin k))} {H : Block p E J 1}


open Relay.Loft

theorem matched_cover (C : Cut p E J) (hp : Standard p) (hf : Matched p)
    (hz : ∀ i, 0 < height p z i) (hr : 0 < R) (o : Fin k) (u : ℝ) :
    Crossing p E J R u ≤ᵐ[pairedLaw p E J] dew p E J o (2*R) u := by
  filter_upwards [law_independent C] with a hi ha
  obtain ⟨hc,q,D,ht,y,hw,f,s,hs,ha,hb,hd⟩ := ha
  have hx (i) : 0 < a.1 i := ((D.left.width_iff.mp hw).1 i).trans_le (Edge.width_mono hw i)
  exact tube_visit D hp.1 ht hw hc hs ha hr hb (hf.budget hp hx hi hz hs f).1 hd o

theorem matched_negligible (C : Cut p E J) (hs : Standard p) (hc : Clean (E++J))
    (hk : 3 ≤ k) (hr : 0 < R) (hz : ∀ i, 0 < height p z i) (hf : Matched p) :
    Tendsto (fun u ↦ (pairedLaw p E J).real (Crossing p E J R u) / scale k u)
      (𝓝[>] 0) (𝓝 0) := by
  let o : Fin k := ⟨0,by omega⟩
  obtain ⟨K,hK,h⟩ := dew_bound C hs hc hk (mul_pos two_pos hr) o hz
  refine decay _ _ (norm_good C hs) hK ?_
  intro u hu
  exact (mul_le_mul_of_nonneg_left (measure_mono_ae (matched_cover C hs hf hz hr o u))
    bot_le).trans (h u hu)

end RankBand

end PMix.Fixed
