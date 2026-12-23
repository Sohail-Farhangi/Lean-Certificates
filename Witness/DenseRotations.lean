module
public import Witness.UniqueRotation
public import Witness.Quotient
/-! Unique invariant measure on the base and on the double quotient. -/
@[expose] public section
noncomputable section
namespace Witness.Torus
open MeasureTheory Set Filter Metric
open scoped Topology

variable {a b : C1} {P : ℕ → ℕ}

theorem first_dense (h : HitsBoxes P a b) : DenseRange fun n : ℕ => n • a := by
  apply Metric.denseRange_iff.mpr
  intro x r hr
  obtain ⟨k,_,hk,_⟩ := h 0 x 0 r hr
  exact ⟨P k,(dist_comm _ _).trans_lt hk⟩

theorem pair_dense (h : HitsBoxes P a b) :
    DenseRange fun n : ℕ => n • (a, (2:ℕ) • b) := by
  apply Metric.denseRange_iff.mpr
  intro x r hr
  obtain ⟨k,_,hk,hk'⟩ := h 0 x.1 (halve x.2) _ (half_pos hr)
  refine ⟨P k,?_⟩
  rw [dist_comm,Prod.dist_eq,max_lt_iff]
  refine ⟨hk.trans (half_lt_self hr),?_⟩
  change dist (P k • ((2:ℕ) • b)) x.2 < r
  rw [smul_comm]
  have hh := scaled_dist 2 (P k • b) (halve x.2)
  rw [halve_double,Nat.cast_ofNat] at hh
  linarith

theorem bottom_unique (h : HitsBoxes P a b) : UniqueLaw (bottom a b) :=
  unique_rotation area (pair_dense h)

theorem first_unique (h : HitsBoxes P a b) : UniqueLaw (rotation m a) :=
  unique_rotation m (first_dense h)

end Witness.Torus
