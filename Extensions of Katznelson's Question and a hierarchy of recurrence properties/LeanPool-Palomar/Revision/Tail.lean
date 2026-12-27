module
public import Revision.Quotient
public import Revision.Bi

/-! Errors are controlled at the whole time, not by multiplying a one-step defect by the time. -/
@[expose] public section
noncomputable section
namespace Katznelson.Drive
open Finset
open scoped Tower.Chain
open Set TopologicalSpace Filter Topology
variable {G : Type} [Group G] [MetricSpace G] [CompactSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
variable [TwoSided G]
namespace Scheme
variable (C : Scheme G)

theorem increment {i : ℤ} {j : ℕ} (hi : |(i:ℝ)| ≤ C.P.T j) (x : C.P.Base) :
    dist (C.Q (j+1) i x) (C.Q j i x) ≤ C.e j - C.e (j+1) := by
  refine C.P.dense.induction_on x (isClosed_le
    ((C.Qcont (j+1) i).dist (C.Qcont j i)) continuous_const) ?_
  intro t
  have hn : C.P.T j ≤ (C.B j).N := Nat.le_of_dvd (C.B j).pos (C.B j).div
  have hu := (C.B j).slow t i hi
  have hh := (C.B j).R.slow t i (hi.trans (by exact_mod_cast hn))
  rw [Qpoint,Qpoint,stage,stage,TwoSided.quot]
  exact (TwoSided.pair _ _ _ _).trans (by linarith)

theorem tail {i : ℤ} {j n : ℕ} (hi : |(i:ℝ)| ≤ C.P.T j) (hn : j ≤ n) (x : C.P.Base) :
    dist (C.Q n i x) (C.Q j i x) ≤ C.e j - C.e n := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have ht := C.increment (hi.trans (by exact_mod_cast C.P.grow.monotone hn)) x
    exact (dist_triangle _ (C.Q n i x) _).trans (by linarith)

theorem stage_turn {j s : ℕ} (hs : s ∈ (C.B j).S) (x : C.P.Base) :
    dist (C.Q (j+1) s x) C.D.c ≤ C.e j - C.e (j+1) := by
  refine C.P.dense.induction_on x (isClosed_le
    ((C.Qcont _ _).dist continuous_const) continuous_const) ?_
  intro t
  obtain ⟨_,hd,hl⟩ := (C.B j).legal s hs
  have hp : C.stage j (t+s) = C.stage j t := by
    apply per_eq (C.per j)
    simp only [Int.cast_add,Int.cast_natCast,(ZMod.natCast_eq_zero_iff _ _).mpr hd,add_zero]
  have ht : |((s:ℤ):ℝ)| ≤ (C.B j).N := by
    rw [Int.cast_natCast,abs_of_nonneg (by positivity)]
    exact_mod_cast hl.le
  have hv := (C.B j).R.slow t s ht
  have hu := (C.B j).turn t s hs
  rw [Qpoint,stage,stage,hp,TwoSided.rotated _ _ _ _ (C.D.central _),Block.pulse,Block.pulse,
    ← mul_assoc C.D.c]
  exact (TwoSided.pair _ _ _ _).trans (by linarith)

omit [TwoSided G] in
theorem sufficient (i : ℤ) : ∀ᶠ j in atTop, |(i:ℝ)| ≤ C.P.T j := by
  filter_upwards [eventually_ge_atTop i.natAbs] with j hj
  have hh := hj.trans (C.P.grow.id_le j)
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  exact_mod_cast hh


end Scheme

end Katznelson.Drive
end
