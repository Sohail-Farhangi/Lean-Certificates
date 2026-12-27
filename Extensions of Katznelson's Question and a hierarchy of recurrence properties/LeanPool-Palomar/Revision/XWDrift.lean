module
public import Revision.XWShift

/-! Periodic first differences and nonzero average imply genuine periodicity. The dense orbit is used to promote an eigenfunction identity. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.Phase
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MeasureTheory
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : System X} {r : ℤ}

def read (T : System X) (x : X) (f : C(X,UnitAddCircle)) (n : ℤ) := f (T n x)

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem read_diff (x : X) (f : C(X,UnitAddCircle)) (a : ℤ) :
    read T x (inc T a f) = diff (read T x f) a := by
  ext n
  change f (T a (T n x)) - f (T n x) = f (T (n+a) x) - _
  rw [add_comm n a,T.add]
  rfl

omit [CompactSpace X] [IsProbabilityMeasure μ] in
theorem settle (h : Respects T μ r) (hr : 0 < r) {x : X}
    (hd : DenseRange (fun n => T n x)) {f : C(X,UnitAddCircle)}
    (hp : Cycles (diff (read T x f) 1)) (he : (∫ y, e (f y) ∂μ) ≠ 0) :
    Cycles (read T x f) := by
  obtain ⟨m,hm,hp⟩ := hp
  have ht := (invariant_iff (read T x f) 1 (m*r)).mp
    (by simpa only [Int.cast_id,mul_comm r m] using hp.int_mul r)
  let c := diff (read T x f) (m*r) 0
  have h0 (n : ℤ) : inc T (m*r) f (T n x) = c := by
    change read T x (inc T (m*r) f) n = _
    rw [read_diff]
    exact one _ ht _
  have hc (y : X) : f (T (m*r) y) - f y = c :=
    congrFun (hd.equalizer (inc T (m*r) f).continuous continuous_const (funext h0)) y
  have hi := sum_shift h m f
  have hq : (fun y => e (move T (m*r) f y)) = fun y => e c * e (f y) :=
    funext fun y => by
      change e (f (T _ y)) = _
      rw [sub_eq_iff_eq_add.mp (hc y),e_add]
  rw [hq, integral_const_mul] at hi
  have hz : c = 0 := e_inj (by rw [e_zero]; exact mul_right_cancel₀ he (hi.trans (one_mul _).symm))
  exact ⟨m*r,mul_pos hm hr,fun n => sub_eq_zero.mp ((one _ ht n).trans hz)⟩


end Katznelson.Lifting.Averaging.Phase
end
