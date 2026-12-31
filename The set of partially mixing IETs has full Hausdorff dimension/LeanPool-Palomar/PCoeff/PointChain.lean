module

public import PCoeff.PointExit
public import PCoeff.PointPrior

/-! # Irreducibility supplies every predecessor test -/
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



namespace Basin
open Cavity Plume
variable {D : ProbeSpace k} {P : Module.End ℝ (Space k)} {Q : Space k}

namespace Moor
variable {G : Set (Joint k)} {Y V₀ : Space k} {S : Finset (Fin k)} {K : ℝ}

namespace Loch
variable {I F Z H₀ : Finset (Fin k)} {b₀ B₀ : ℝ}

namespace Point
variable {B₁ B₂ : List (Fin k)}


theorem chain (hp : p.Valid) (hs : ¬ Order.split p) (hi : i ∉ I)
    (hc : z ∈ cone p) (hx : 0 ≤ x w)
    (hh : ∀ m ∈ I, height p z m * x w ≤ R*Q m * (height p z ⬝ᵥ x))
    (hr : Readout p w x z Q R u G K) : Reachable p w G K I Q := by
  intro S hS hn
  obtain ⟨m,hm,F,hf,ho⟩ := exit hp hs (fun ht ↦ hi (hS ht)) hn
  exact ⟨m,hm,F,hr.localize m F ((mul_le_mul_of_nonneg_right (flag hp hc hf) hx).trans
    (hh m (hS hm))),ho⟩
end Point

end Loch


end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
