module

public import PCoeff.MoorEnds

/-! # The two terminal heights bound the sum of all exterior coordinates -/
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


theorem extremes (hp : p.Valid) (hc : z ∈ cone p) (hi : Terminal p.top i)
    (hj : Terminal p.bottom j) (hij : i ≠ j) :
    |z i| ≤ height p z i + height p z j ∧ |z j| ≤ height p z i + height p z j ∧
    |gather (outer i j) z| ≤ height p z i + height p z j := by
  have h₀ : Suspend.up p z i + z i = ∑ m, z m :=
    hi.total hp.1 (fun m ↦ (hp.2.2 m).1) z
  have h₁ : -dn p z j + z j = ∑ m, z m := by
    rw [dn,neg_neg]
    exact hj.total hp.2.1 (fun m ↦ (hp.2.2 m).2) z
  have hu := above hp hc hi hij.symm
  have hd := below hp hc hj hij
  have hb : gather (outer i j) z + z j + z i = ∑ m, z m := by
    rw [gather_at,outer,Finset.sum_erase_add _ _ (by simp [hij.symm] : j ∈ Finset.univ.erase i),
      Finset.sum_erase_add _ _ (Finset.mem_univ _)]
  simp only [abs_le,height_eq]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
    linarith only [h₀,h₁,hu,hd,hb,hc.1 i,hc.2 i,hc.1 j,hc.2 j]

end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
