module
public import Revision.DGRaw

/-! The prefix uses real heights, the last axis uses a sphere clock, and the outer interpolation uses parity. -/
@[expose] public section
noncomputable section
namespace Katznelson.DualGraph
open Finset
open Set TopologicalSpace Filter Topology Function
open FiniteRotation Spin


namespace Plan.Family
variable {m n : ℕ} {κ : ℝ} {O : Head m κ} {I : Plan O n} (F : I.Family)

variable [NeZero n]
def partialRead (k : ℕ) (x : F.Space) (c : ℤ) :=
  I.core.g (FiniteRotation.light I.T.P (F.ht k x))
    (fun v => F.raw k x (combine k c (ticks I.T.P (F.ht k x) v)))

def read (k : ℕ) (x : F.Space) :=
  O.mid.g (weight O.S (F.dial k x)) (fun b => F.partialRead k x (tag O.S (F.dial k x) b))

def paint (x : F.Space) :=
  O.top.g (wt (F.lv x/2)) (fun b => F.read (layer (F.lv x) b) x)

variable {F} {k : ℕ} {x y : F.Space} {a : Move n}

theorem edge.partial_ok (h : F.edge x y a) (hx : |F.lv x-k| < 1) (hy : |F.lv y-k| < 1)
    {c c' : ℤ} (hc : |c| ≤ (O.S.P:ℤ)+1) (hc' : |c'| ≤ (O.S.P:ℤ)+1)
    (he : c' = c + current a k) :
    dist (F.partialRead k y c') (twist O.mid.s (mult a) * F.partialRead k x c) ≤ O.mid.tol := by
  refine I.core.ok _ _ _ _ _ (light_some _ _) (light_some _ _)
    (fun v => light_change v (fun i => I.T.weight (early_bound a k i) (h.tracks hx i) _)) ?_
  intro v hv hv'
  have ht := tick_change I.T (early_bound a k) (h.tracks hx) hv hv'
  exact h.raw_ok hx hy (I.combine_bound _ (fun _ => pick_bound I.T.hp _ _) hc)
    (I.combine_bound _ (fun _ => pick_bound I.T.hp _ _) hc') (combine_shift he ht)

theorem edge.read_ok (h : F.edge x y a) (hx : |F.lv x-k| < 1) (hy : |F.lv y-k| < 1) :
    dist (F.read k y) (twist O.top.s (mult a) * F.read k x) ≤ O.top.tol := by
  have ht := O.read _ _ _ (current_bound a k) (h.clock k)
  refine O.mid.ok _ _ _ _ _ (peaked _ _) (peaked _ _) (fun b => (ht b).1) ?_
  intro b hb hb'
  exact h.partial_ok hx hy (pick_bound O.S.hp _ _) (pick_bound O.S.hp _ _) ((ht b).2 hb hb')

theorem edge.ok (h : F.edge x y a) :
    dist (F.paint y) (twist m (mult a) * F.paint x) ≤ κ := by
  refine O.top.ok _ _ _ _ _ (wt_peak _) (wt_peak _) (layer_change h.change) ?_
  intro b hb hb'
  obtain ⟨_,hx⟩ := layer_error (F.level_bound x).1 (F.level_bound x).2 hb
  obtain ⟨_,hy⟩ := layer_error (F.level_bound y).1 (F.level_bound y).2 hb'
  rw [layer_same h.change hb hb'] at hy ⊢
  exact h.read_ok hx hy

end Plan.Family

end Katznelson.DualGraph
end
