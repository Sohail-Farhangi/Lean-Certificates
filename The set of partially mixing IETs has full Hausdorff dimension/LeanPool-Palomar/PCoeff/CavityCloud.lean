module

public import PCoeff.CavityDust

/-! # Negligible mass of every compacted visit over all charts -/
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

namespace Cavity
variable {E J : List (Arrow (Fin k))}


abbrev Scope (p : Rows (Fin k)) := Charts p × Fin k × Bool

def cloud (p : Rows (Fin k)) (E J : List (Arrow (Fin k))) (u : ℝ) :=
  ⋃ b : Scope p, dust p b.1.val E J b.2.1 b.2.2 u

theorem vanished (C : Cut p E J) (hs : Standard p) (hc : Clean (E++J)) (ha : 0 < a) :
    Tendsto (fun u ↦ (pairedLaw p E J).real (cloud p E J (a*u)) / scale k u)
      (𝓝[>] 0) (𝓝 0) := by
  let _ := Fintype.ofFinite (Charts p)
  choose K hK hb using fun b : Scope p ↦ dust_bound C hs hc b.1.property ha b.2.1 b.2.2
  apply decay _ _ (norm_good C hs) (Finset.sum_nonneg (s:=Finset.univ) (fun b _ ↦ hK b))
  intro u hu
  refine (mul_le_mul_of_nonneg_left (measure_iUnion_le _) bot_le).trans ?_
  rw [tsum_fintype,Finset.mul_sum,Finset.sum_mul,
    ENNReal.ofReal_sum_of_nonneg (fun b _ ↦ mul_nonneg (hK b) (pow_nonneg hu.1.le _))]
  exact Finset.sum_le_sum fun b _ ↦ hb b u hu

end Cavity

end Strand

end Hinge

end Prism
end PMix.Fixed
