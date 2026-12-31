module

public import PCoeff.StrandTarget

/-! # Length outside an interval for arbitrary signed input coordinates -/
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


theorem clip (a b c d : ℝ) : share (Ico a b)ᶜ (Ico c d) =
    max (d-c) 0 - max (min b d - max a c) 0 := by
  have hh := measureReal_union (μ:=volume)
    (show Disjoint (Ico a b ∩ Ico c d) ((Ico a b)ᶜ ∩ Ico c d) from
      Set.disjoint_left.mpr fun _ ht hh ↦ hh.1 ht.1)
    (measurableSet_Ico.compl.inter measurableSet_Ico)
    (measure_ne_top_of_subset inter_subset_right (by simp))
    (measure_ne_top_of_subset inter_subset_right (by simp))
  rw [← Set.union_inter_distrib_right,Set.union_compl_self,Set.univ_inter,
    Set.Ico_inter_Ico,measureReal_def,measureReal_def,Real.volume_Ico,Real.volume_Ico,
    ENNReal.toReal_ofReal',ENNReal.toReal_ofReal'] at hh
  exact (eq_sub_iff_add_eq'.mpr hh.symm)

end Strand

end Hinge

end Prism
end PMix.Fixed
