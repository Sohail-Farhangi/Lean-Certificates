module
public import Revision.JCompact
public import Revision.CountTests

/-! A continuous invariant pseudometric from a compact group observation. -/
@[expose] public section
noncomputable section
namespace Katznelson.Hull
open Finset
open Set Filter Topology Function
open TopologicalSpace

variable {G : Type} [Group G] [TopologicalSpace G]

structure Cost (G : Type) [Group G] [TopologicalSpace G] where
  w : G → ℝ
  cont : Continuous w
  nonneg : ∀ x, 0 ≤ w x
  unit : w 1 = 0
  inv : ∀ x, w x⁻¹ = w x
  mul : ∀ x y, w (x*y) ≤ w x + w y

namespace Cost
variable (a : Cost G)
theorem sides {x y : G} (hx : a.w x = 0) (hy : a.w y = 0) (z : G) :
    a.w (x⁻¹*z*y) = a.w z := by
  have h {g h : G} (hu : a.w g = 0) (hv : a.w h = 0) (v : G) : a.w (g⁻¹*v*h) ≤ a.w v := by
    have e := (a.mul _ h).trans (add_le_add_left (a.mul g⁻¹ v) (a.w h))
    simpa only [a.inv,hu,hv,add_zero,zero_add] using e
  apply le_antisymm (h hx hy z)
  have hr := h ((a.inv x).trans hx) ((a.inv y).trans hy) (x⁻¹*z*y)
  simpa [mul_assoc] using hr
end Cost

variable [IsTopologicalGroup G] [CompactSpace G]

def scansAll (f : C(G,ℝ)) : C(G,C(G,ℝ)) :=
  (⟨fun p : G × G => f (p.2*p.1),
    f.continuous.comp (continuous_snd.mul continuous_fst)⟩ : C(G × G,ℝ)).curry

theorem scans_invariant (f : C(G,ℝ)) (x y z : G) :
    dist (scansAll f (z*x)) (scansAll f (z*y)) = dist (scansAll f x) (scansAll f y) := by
  have h (a b c : G) : dist (scansAll f (c*a)) (scansAll f (c*b)) ≤
      dist (scansAll f a) (scansAll f b) := by
    apply (ContinuousMap.dist_le dist_nonneg).mpr
    intro u
    change dist (f (u*(c*a))) (f (u*(c*b))) ≤ _
    rw [← mul_assoc,← mul_assoc]
    exact ContinuousMap.dist_apply_le_dist (f:=scansAll f a) (g:=scansAll f b) (u*c)
  exact le_antisymm (h _ _ _) (by simpa using h (z*x) (z*y) z⁻¹)

def observed (f : C(G,ℝ)) : Cost G where
  w x := dist (scansAll f 1) (scansAll f x)
  cont := continuous_const.dist (scansAll f).continuous
  nonneg _ := dist_nonneg
  unit := dist_self _
  inv x := by rw [← scans_invariant _ _ _ x,mul_one,mul_inv_cancel,dist_comm]
  mul x y := by
    have ht := scans_invariant f 1 y x
    rw [mul_one] at ht
    exact (dist_triangle _ (scansAll f x) _).trans_eq (congrArg (_ + ·) ht)

end Katznelson.Hull
end
