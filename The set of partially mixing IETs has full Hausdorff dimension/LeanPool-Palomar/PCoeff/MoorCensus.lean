module

public import PCoeff.MoorQuilt

/-! # A negligible union over charts, pairs and short words -/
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

variable {N : ℕ} {L : Tags k N}


abbrev Scheme (p : Rows (Fin k)) := Charts p → Letters k → Screen k

def census (F : Scheme p) (E J : List (Arrow (Fin k))) (R u : ℝ) :=
  ⋃ I : Basin.Index p, (F I.1 I.2.1).quilt p I.1.val E J (I.2.2.1::I.2.2.2.val) R u

theorem census_negligible (F : Scheme p) (C : Cut p E J) (hs : Standard p)
    (hc : Clean (E++J)) (hr : 0 < R) :
    Tendsto (fun u ↦ (pairedLaw p E J).real (census F E J R u) / scale k u)
      (𝓝[>] 0) (𝓝 0) := by
  let _ := Fintype.ofFinite (Basin.Index p)
  have hh := series_nn k
  apply decay _ _ (norm_good C hs)
    (show 0 ≤ (Fintype.card (Basin.Index p) : ℝ) * series k * (8*(8*R)^2)^k by positivity)
  intro u hu
  rw [mul_assoc,mul_assoc]
  change Small p E J (census F E J R u) _
  apply small_finite
  · have := hu.1
    positivity
  intro I
  exact (F I.1 I.2.1).bound C hs hc I.1.property hr hu.1 (List.mem_cons_self ..)

end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
