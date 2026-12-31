module

public import PCoeff.MoorPrefix
public import PCoeff.FogTip
public import PCoeff.CavityWinning

/-! # Suspension coordinates away from the two row ends -/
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


theorem above (hp : p.Valid) (hc : z ∈ cone p) (hi : Terminal p.top i) (hm : m ≠ i) :
    -Suspend.up p z m ≤ z m := by
  obtain ⟨n,h⟩ := hi.next hp.1 (fun m ↦ (hp.2.2 m).1) hm
  have he : Suspend.up p z n = Suspend.up p z m + z m := h z
  linarith only [he,hc.1 n]

theorem below (hp : p.Valid) (hc : z ∈ cone p) (hj : Terminal p.bottom j) (hm : m ≠ j) :
    z m ≤ dn p z m := by
  obtain ⟨n,h⟩ := hj.next hp.2.1 (fun m ↦ (hp.2.2 m).2) hm
  have he : dn p z n = dn p z m - z m := by rw [dn,dn,h z]; ring
  linarith only [he,hc.2 n]

theorem interior_bound (hp : p.Valid) (hc : z ∈ cone p)
    (hi : Terminal p.top i) (hj : Terminal p.bottom j) (hm : m ∈ outer i j) :
    |z m| ≤ height p z m := by
  simp [outer] at hm
  rw [abs_le,height_eq]
  constructor <;> linarith only [above hp hc hi hm.2,below hp hc hj hm.1,hc.1 m,hc.2 m]

end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
