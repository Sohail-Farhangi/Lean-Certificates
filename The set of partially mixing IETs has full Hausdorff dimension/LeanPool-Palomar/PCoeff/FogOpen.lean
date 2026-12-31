module

public import PCoeff.MistRival

/-! # A sum of all but two coordinates cannot vanish on an open cone -/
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


theorem nonflat (hk : 3 ≤ k) (h : (interior (cone p)).Nonempty) (i j : Fin k) :
    ¬ ∀ z ∈ cone p, (∑ m, z m) = z i + z j := by
  rintro he
  obtain ⟨z,hz⟩ := h
  have ht : Tendsto (fun r : ℝ ↦ z + r • (1 : Fin k → ℝ)) (𝓝[>] 0) (𝓝 z) := by
    have hh : Continuous (fun r : ℝ ↦ z + r • (1 : Fin k → ℝ)) := by fun_prop
    simpa [ContinuousWithinAt] using (hh.continuousWithinAt (s:=Ioi 0) (x:=0))
  obtain ⟨r,hr,hh⟩ := ((show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin).and
    (ht.eventually (mem_interior_iff_mem_nhds.mp hz))).exists
  have hm := he _ hh
  simp [Finset.sum_add_distrib,he z (interior_subset hz)] at hm
  have hk' : (3:ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

end Strand

end Hinge

end Prism
end PMix.Fixed
