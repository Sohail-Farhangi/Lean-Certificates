module
public import Revision.ZABasic
public import Revision.ZAResidue

/-! Conjugating a degree stabilizer gives the stabilizer of the transported label. -/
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
theorem sends (i : ℕ) (p u : Poly) (t : ℤ) :
    Sends (F.a u t) (F.group i p) (F.group i (u + taylor t p)) := by
  rintro _ ⟨v,s,h,rfl⟩
  rw [F.inv,F.mul,F.mul]
  refine ⟨_,_,?_,rfl⟩
  have he : u + taylor t v + taylor (t+s) (-taylor (-t) u) +
      taylor (t+s + -t) (u + taylor t p) - (u + taylor t p) =
      taylor t (v + taylor s p - p) := by
    simp only [map_add,map_sub,map_neg,taylor_taylor,show t+s + -t = s by omega,
      add_comm s t]
    abel
  rwa [he,natDegree_taylor]

theorem transports (i : ℕ) (p u : Poly) (t : ℤ) :
    Transports (F.a u t) (F.group i p) (F.group i (u + taylor t p)) := by
  refine ⟨F.sends i p u t,?_⟩
  rw [F.inv]
  have h := F.sends i (u+taylor t p) (-taylor (-t) u) (-t)
  rwa [map_add,taylor_taylor,neg_add_cancel,taylor_zero,neg_add_cancel_left] at h

theorem same (h : (p-q).natDegree ≤ i+1) : F.group i p = F.group i q := by
  have a (p q : Poly) (h : (p-q).natDegree ≤ i+1) : F.group i q ⊆ F.group i p := by
    rintro _ ⟨u,t,hu,rfl⟩
    refine ⟨u,t,?_,rfl⟩
    have he : u + taylor t p - p = (u + taylor t q - q) + (taylor t (p-q) - (p-q)) := by
      rw [map_sub]; abel
    rw [he]
    exact plus_degree hu (difference h t)
  exact Set.Subset.antisymm (a _ _ (by rwa [← neg_sub p q,natDegree_neg])) (a _ _ h)
end Drift

end Katznelson.Lifting.Averaging.ZeroMean
end
