module
public import Revision.ZANormal
public import Revision.ZAPower

/-! Use the coefficient before passage to the represented group; the action need not be faithful. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.ZeroMean
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
open Polynomial Degree
variable {R : Type} [CommRing R] [Algebra ℝ R] {φ : State R}
namespace Drift
variable (F : Drift φ) {Y : Base φ} {p q r : Poly} {i j : ℕ}
def Charge (i : ℕ) (p : Poly) (c : ℤ) (g : Sym R) :=
  ∃ u t, (u + taylor t p - p).natDegree ≤ i+1 ∧
     (u + taylor t p - p).coeff (i+1) = c ∧ g = F.a u t

variable {F} {g b : Sym R} {c d : ℤ}
theorem Charge.high (h : F.Charge i p c g) : g ∈ F.group (i+1) p := by
  obtain ⟨u,t,h,_,rfl⟩ := h
  exact ⟨_,_,h,rfl⟩

theorem Charge.low (h : F.Charge i p 0 g) : g ∈ F.group i p := by
  obtain ⟨u,t,h,e,rfl⟩ := h
  exact ⟨_,_,fall_degree h e,rfl⟩

theorem coeff_fix {v : Poly} (hv : v.natDegree ≤ i+1) (t : ℤ) :
    (taylor t v).coeff (i+1) = v.coeff (i+1) := by
  have h := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (difference hv t) (Nat.lt_succ_self i))
  rwa [coeff_sub,sub_eq_zero] at h

theorem Charge.mul (h : F.Charge i p c g) (h' : F.Charge i p d b) :
    F.Charge i p (c+d) (g*b) := by
  obtain ⟨u,t,hu,e,rfl⟩ := h
  obtain ⟨v,s,hv,e',rfl⟩ := h'
  have he : u + taylor t v + taylor (t+s) p - p =
      (u + taylor t p - p) + taylor t (v + taylor s p - p) := by
    rw [map_sub,map_add,taylor_taylor]; abel
  refine ⟨_,_,?_,?_,F.mul u t v s⟩
  · rw [he]; exact plus_degree hu (by rwa [natDegree_taylor])
  rw [he,coeff_add,coeff_fix hv,e,e']
end Drift

end Katznelson.Lifting.Averaging.ZeroMean
end
