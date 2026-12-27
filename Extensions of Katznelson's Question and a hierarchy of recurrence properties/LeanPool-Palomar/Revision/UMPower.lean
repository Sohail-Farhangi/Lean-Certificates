module
public import Revision.ULHold

/-! Power calculus modulo the closed configuration subgroup. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace RegisterAction
open scoped Pointwise
namespace Stability

variable {A : Register} {K : Type} [Group K] [TopologicalSpace K]
    {P : Pack A K} {x y z : Array A K}

theorem Rel.power (h : Rel P x y) (hy : y ∈ L P) (m : ℕ) :
    Rel P (x^m) (y^m) := by
  induction m with
  | zero => rw [pow_zero,pow_zero]; exact refl _ _
  | succ m ih =>
    rw [pow_succ',pow_succ']
    simpa only [Rel,mul_inv_rev,mul_assoc,inv_mul_cancel_left] using
      P.H.mul_mem (show x*y⁻¹ ∈ P.H from h)
        (hy.1 _ (show x^m*(y^m)⁻¹ ∈ P.H from ih))

theorem Rel.in_group (h : Rel P x y) (hy : y ∈ P.H) : x ∈ P.H := by
  simpa using P.H.mul_mem (show x*y⁻¹ ∈ P.H from h) hy

theorem Rel.append (h : Rel P x y) (z : Array A K) : Rel P (x*z) (y*z) := by
  simpa only [Rel,mul_inv_rev,mul_assoc,mul_inv_cancel_left] using h

def Centers (x : Array A K) := ∀ z, Commute x z

theorem torsion_diff {m : ℕ} (hx : x ∈ L P) (hx' : x^m ∈ P.H)
    (hy' : y^m ∈ P.H) (hz : z ∈ L P) (hc : Centers (A:=A) z) (he : Rel P (y*x⁻¹) z) :
    (y*x⁻¹)^m ∈ P.H := by
  have he' : Rel P y (z*x) := by simpa only [inv_mul_cancel_right] using he.append x
  have hh := (he'.power ((L P).mul_mem hz hx) m).symm.in_group hy'
  rw [(hc x).mul_pow] at hh
  exact (he.power hz m).in_group (by simpa using P.H.mul_mem hh (P.H.inv_mem hx'))

end Stability

end RegisterAction

end Katznelson.Lifting
end
