module

public import PCoeff.CoilAlign
public import PCoeff.CoilLater

/-! # The prefix equations split over matching sets of letters -/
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


theorem cut_aligned (h : Aligned (A++C) (B++D) v)
    (hn : (A++C).Nodup) (he : A.Perm B) :
    Aligned A B v ∧ Aligned C D v := by
  constructor
  · intro i hi
    have hv := h i (List.mem_append_left _ hi)
    rwa [position_in _ _ hi,position_in _ _ (he.mem_iff.mp hi)] at hv
  intro i hi
  have hv := h i (List.mem_append_right _ hi)
  have ha : i ∉ A := fun hm ↦ hn.disjoint hm hi
  have hb : i ∉ B := fun hm ↦ ha (he.mem_iff.mpr hm)
  rw [pos_later ha,pos_later hb,show spanLen A v = spanLen B v from (he.map v).sum_eq] at hv
  exact add_left_cancel hv

end Coil
end Hinge
end Prism
end PMix.Fixed
