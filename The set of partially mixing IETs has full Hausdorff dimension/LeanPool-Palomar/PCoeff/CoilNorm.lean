module

public import PCoeff.CoilSquare

/-! # Counting the nonzero coordinates at unit scale -/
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

variable {a b c d e : Fin k} {C D E F : List (Fin k)}


namespace Coil
variable {P Q X Y L R M N : List (Fin k)}

variable {n m : ℕ} {J K P₁ P₂ Q₁ Q₂ : List (Fin k)}

open PMix.Fixed.RankBand.Relay.Loft.Reflected
variable {v : Fin k → ℝ}

open PMix.Fixed.RankBand.Relay PMix.Window


theorem Spine.norm (h : Spine p L) (hp : p.Valid) (hv : height p v = 0)
    (hu : |∑ i, v i| = 1) : ∑ i, v i * v i = (L.length:ℝ) := by
  have hn := hp.1.sublist h.top
  rw [← Finset.sum_subset (Finset.subset_univ L.toFinset) (fun i _ hi ↦ by
    rw [h.outside v hv i (by simpa using hi),zero_mul])]
  rw [Finset.sum_congr (rfl : L.toFinset = L.toFinset)
    (g:=fun _ ↦ (1:ℝ)) (fun i hi ↦ h.square hp hv hu (by simpa using hi))]
  simp [List.toFinset_card_of_nodup hn]

end Coil
end Hinge
end Prism
end PMix.Fixed
