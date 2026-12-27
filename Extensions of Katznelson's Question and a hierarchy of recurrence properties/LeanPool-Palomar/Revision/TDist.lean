module
public import Revision.TTri

/-! Invariant distances on the fibers and a base calculation. -/
@[expose] public section
noncomputable section
namespace Katznelson.Stack
open Finset
open Set TopologicalSpace Filter Topology Function
open Hull Hull.Motion
open CentralShift DualGraph Drive
open scoped Matrix.Norms.L2Operator Tower.Chain


def rightMap : C(Pool,C(Pool,Pool)) :=
  (⟨fun t : Pool × Pool => t.2 * t.1,continuous_snd.mul continuous_fst⟩ :
    C(Pool × Pool,Pool)).curry

theorem right_inj : Injective rightMap := by
  intro x y h
  have hh : (1:Pool)*x = 1*y := DFunLike.congr_fun h 1
  simpa using hh

theorem right_le (t x y : Pool) :
    dist (rightMap (t*x)) (rightMap (t*y)) ≤ dist (rightMap x) (rightMap y) := by
  apply (ContinuousMap.dist_le dist_nonneg).mpr
  intro z
  change dist (z*(t*x)) (z*(t*y)) ≤ _
  rw [← mul_assoc,← mul_assoc]
  exact ContinuousMap.dist_apply_le_dist (f:=rightMap x) (g:=rightMap y) (z*t)

theorem right_isom {x y u v : Pool} (he : x⁻¹ * y = u⁻¹ * v) :
    dist (rightMap x) (rightMap y) = dist (rightMap u) (rightMap v) := by
  apply le_antisymm
  · have h := right_le (x*u⁻¹) u v
    rwa [inv_mul_cancel_right,mul_assoc,← he,mul_inv_cancel_left] at h
  · have h := right_le (u*x⁻¹) x y
    rwa [inv_mul_cancel_right,mul_assoc,he,mul_inv_cancel_left] at h

theorem root_rank {Y : Type} [TopologicalSpace Y] [Nonempty Y] {T : System Y}
    (f : Y → Base) (hc : Continuous f) (hi : Injective f)
    (ha : ∀ j, ∃ t, ∀ x, f (T j x) = t + f x) : RankLE 1 T := by
  let E := (⟨fun z : Base × Base => z.1 + z.2,
    continuous_fst.add continuous_snd⟩ : C(Base × Base,Base)).curry
  have inj : Injective E := by
    intro x y h
    have ht : x + 0 = y + 0 := congrArg (fun u : C(Base,Base) => u 0) h
    simpa using ht
  have hl (t x y : Base) : dist (E (t+x)) (E (t+y)) ≤ dist (E x) (E y) := by
    apply (ContinuousMap.dist_le dist_nonneg).mpr
    intro z
    change dist (t+x+z) (t+y+z) ≤ _
    rw [add_comm t x,add_assoc,add_comm t y,add_assoc]
    exact ContinuousMap.dist_apply_le_dist (f:=E x) (g:=E y) (t+z)
  apply rank_one (d:=fun x y => dist (E (f x)) (E (f y)))
  have h := E.continuous.comp hc
  refine ⟨((h.comp continuous_fst).dist (h.comp continuous_snd)).continuousOn,
    fun _ => dist_self _,fun x y _ he => dist_pos.mpr (inj.ne (hi.ne he)),
    fun _ _ _ => dist_comm _ _,fun _ _ _ _ _ => dist_triangle _ _ _,fun j x y _ => ?_⟩
  obtain ⟨t,ht⟩ := ha j
  rw [ht,ht]
  exact le_antisymm (hl t _ _) (by simpa only [neg_add_cancel_left] using hl (-t) (t+f x) (t+f y))

end Katznelson.Stack
end
