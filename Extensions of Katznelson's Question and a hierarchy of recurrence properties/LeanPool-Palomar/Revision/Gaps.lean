module
public import Revision.Limit
public import Revision.Spread

/-! What the grid samples on an integer orbit and how far the limiting action can move it. -/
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

def gap (j : ℕ) (l : Fin (C.B j).R.m) : ℤ := (l.val:ℤ)*(C.B j).N

omit [TwoSided G] in
theorem gap_bound (j : ℕ) (l : Fin (C.B j).R.m) :
    |((C.gap j l):ℝ)| ≤ C.P.T (j+1) := by
  rw [C.next,Block.period,gap,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,Nat.cast_mul,
    abs_of_nonneg (by positivity)]
  gcongr
  exact l.isLt.le

omit [TwoSided G] in
theorem gap_zero (j : ℕ) (l : Fin (C.B j).R.m) :
    (C.gap j l : ZMod (C.P.T j)) = 0 := by
  rw [gap,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,(ZMod.natCast_eq_zero_iff _ _).mpr (C.B j).div,
    mul_zero]

theorem gap_same (j : ℕ) (l : Fin (C.B j).R.m) (p : C.X) :
    C.P.coord j (C.system (C.gap j l) p).1 = C.P.coord j p.1 := by
  change C.P.coord j (C.P.shift _ p.1) = _
  rw [C.P.move,C.gap_zero,zero_add]

def premul (j : ℕ) (x : ℤ) := C.stage j x * (C.B j).u x

def postmul (j : ℕ) (x : ℤ) (v : G) := (C.stage (j+1) x)⁻¹ * v

omit [TwoSided G] in
theorem gap_value (j : ℕ) (l : Fin (C.B j).R.m) (x : ℤ) (v : G) :
    C.Q (j+1) (C.gap j l) (C.P.point x) * v =
      C.premul j x * (C.B j).R.h (x+C.gap j l) * C.postmul j x v := by
  have h₁ : C.stage j (x+C.gap j l) = C.stage j x := by
    apply per_eq (C.per j)
    rw [Int.cast_add,C.gap_zero,add_zero]
  have h₂ : (C.B j).u (x+C.gap j l) = (C.B j).u x := by
    simpa [gap] using (C.B j).per.int_mul (l.val:ℤ) x
  rw [Qpoint,stage,h₁,Block.pulse,h₂,premul,postmul]
  simp only [mul_assoc]

theorem gap_error (j : ℕ) (l : Fin (C.B j).R.m) (x : ℤ) (v y : G)
    (hy : dist ((C.B j).R.h (x+C.gap j l)) y < C.cost j) :
    dist (C.system (C.gap j l) (C.P.point x,v)).2
      (C.premul j x * y * C.postmul j x v) ≤ C.e j := by
  refine (dist_triangle _ (C.Q (j+1) (C.gap j l) (C.P.point x)*v) _).trans ?_
  change dist (C.limit _ _ * v) _ + _ ≤ _
  rw [TwoSided.r,C.gap_value,TwoSided.r,TwoSided.l]
  have he := C.near (C.gap_bound j l) (C.P.point x)
  unfold cost at hy
  linarith [C.dec (Nat.lt_succ_self j)]

end Scheme

end Katznelson.Drive
end
