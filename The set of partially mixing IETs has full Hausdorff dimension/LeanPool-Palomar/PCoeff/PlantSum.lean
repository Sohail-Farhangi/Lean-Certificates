module

public import PCoeff.PlantPrice

/-! # Summing over the choices hidden by the prescriptions -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}

open Real Pressure PMix.Tree
open scoped Classical
namespace Plant
variable {α ι : Type} [Fintype ι] {G : Gauge α} {p ε : ℝ} {n : ℕ}

open Site Charts
variable (F : Free G p ι) (S : ℕ → Option (Bundle α))


def assignFin (v : Fin n → ι) : Choices (initial (sites F S) n) :=
  fun j ↦ assign F (S j) (v j)

theorem fibres (x : Choices (initial (sites F S) n)) :
    (∑ v : Fin n → ι, if assignFin F S v = x then ∏ j, F.P.free (v j) else 0) =
      (sample (initial (sites F S) n)).w x := by
  let g (j : Fin n) (i : ι) : ℝ := if assign F (S j) i = x j then F.P.free i else 0
  have hv (v : Fin n → ι) :
      (if assignFin F S v = x then ∏ j, F.P.free (v j) else 0) = ∏ j, g j (v j) := by
    split_ifs with h
    · refine Finset.prod_congr rfl (fun j _ ↦ ?_)
      exact (ite_eq_left (show assign F (S j) (v j) = x j from congrFun h j)).symm
    · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (show g i (v i) = 0 from ite_eq_right hi)).symm
  simp_rw [hv]
  rw [← Fintype.prod_sum g]
  exact Finset.prod_congr rfl fun j _ ↦ distribute F _ _

end Plant


end Radial

end PMix.Fixed
