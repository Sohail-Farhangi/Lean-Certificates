module

public import PCoeff.DockVisit
public import PCoeff.DockRecover
public import PCoeff.BulkGoal
public import PCoeff.ChartMeasure

/-! # Divergent stationary ratios outside the solitary classes -/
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


open Peak Return Dock Traverse.Twins
variable {π : Equiv.Perm (Fin k)} (S : Shining π)

theorem extra_label (hk : 4 ≤ k) (i j : Fin k) : ∃ o, o ≠ i ∧ o ≠ j := by
  by_contra! h
  have hu : Finset.univ ⊆ ({i,j} : Finset (Fin k)) := by
    intro o _
    simp only [Finset.mem_insert,Finset.mem_singleton]
    exact or_iff_not_imp_left.mpr (h o)
  have hm := (Finset.card_le_card hu).trans (Finset.card_insert_le _ _)
  rw [Finset.card_univ,Fintype.card_fin,Finset.card_singleton] at hm
  omega

theorem twin_abundant (hk : 4 ≤ k) (hp : Reach S.row p) (hh : Pair p i j) :
    Abundant S := by
  obtain ⟨o,hi,hj⟩ := extra_label hk i j
  obtain ⟨d,hd,hv⟩ := middle_pos S.cut S.standard hp
  have hL := fee_pos S.cut
  have hM := rate_pos S.cut p hd
  let K := Speed.length S.L * missRate p S.L d
  have hK : 0 < K := mul_pos (inv_pos.mp hL) hM
  apply recovered (B:=moment S.row S.L S.R (2*k+1)) (by omega : 2 ≤ k)
    (coeff_pos S.cut S.standard hd hv) hK (f:=bulk (test S.row S.L S.R))
  have ht : 0 < S.eps * (Speed.length S.L)⁻¹ ^ 2 :=
    mul_pos S.small (pow_pos hL _)
  filter_upwards [unit_small,(dilate hM).eventually
      ((eventually_lt_nhds S.small).filter_mono nhdsWithin_le_nhds),
    (eventually_lt_nhds ht).filter_mono nhdsWithin_le_nhds,(dilate hK).eventually unit_small]
    with u hu h₁ h₂ h₃ R hR
  have hm := observed_meas S.cut S.standard (Mosaic.rail_of S.label.axis) S.zone.1 S.small h₃.2
  refine visit_ineq S.cut S.standard S.clean hp hh hu hd ?_ hm (2*k) hR
  intro D a hx hz he
  exact ⟨⟨_,hz,he.2.1⟩,D.hit S.cut S.standard hh hi hj hd
    (fun x ha ↦ (S.zone.1 x ha).1) hu.1 h₁ h₂ hx hz he⟩

end Prism
end PMix.Fixed
