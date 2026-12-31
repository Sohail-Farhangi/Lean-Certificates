module

public import PCoeff.FogDetect

/-! # A nonempty sum cannot vanish identically on the suspension cone -/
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


theorem no_flat_sum (ho : (interior (cone p)).Nonempty)
    {S : Finset (Fin k)} (hs : S.Nonempty) :
    ¬ ∀ y ∈ cone p, ∑ i ∈ S, y i = 0 := by
  intro he
  obtain ⟨z,hz⟩ := ho
  have ht : Tendsto (fun r : ℝ ↦ z + r • (1 : Fin k → ℝ)) (𝓝[>] 0) (𝓝 z) := by
    have hh : Continuous (fun r : ℝ ↦ z + r • (1 : Fin k → ℝ)) := by fun_prop
    simpa [ContinuousWithinAt] using (hh.continuousWithinAt (s:=Ioi 0) (x:=0))
  obtain ⟨r,hr,hh⟩ := ((show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin).and
    (ht.eventually (mem_interior_iff_mem_nhds.mp hz))).exists
  have hm := he _ hh
  have h₁ := (Finset.card_pos.mpr hs).ne'
  simp [Finset.sum_add_distrib,he z (interior_subset hz),h₁,hr.ne'] at hm

end Strand

end Hinge

end Prism
end PMix.Fixed
