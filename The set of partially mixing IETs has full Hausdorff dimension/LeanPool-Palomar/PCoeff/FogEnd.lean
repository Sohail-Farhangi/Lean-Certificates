module

public import PCoeff.FogDecay
public import PCoeff.FogDew
public import PCoeff.FogLocate

/-! # Bounded-ratio primitive hits are negligible on the logarithmic scale -/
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

open Dock Return PMix.Marker Radial
variable {R : ℝ} {E J : List (Arrow (Fin k))} {H : Block p E J 1}


theorem negligible (C : Cut p E J) (hs : Standard p) (hc : Clean (E++J))
    (hk : 3 ≤ k) (hr : 0 < R) (w : Fin k) (hz : ∀ i, 0 < height p z i) :
    Tendsto (fun u ↦ (pairedLaw p E J).real (dew p E J w R u) / scale k u)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨K,hK,h⟩ := dew_bound C hs hc hk hr w hz
  exact decay _ _ (norm_good C hs) hK h

end Strand

end Hinge

end Prism
end PMix.Fixed
