module
public import Revision.XICore
public import Mathlib.LinearAlgebra.Multilinear.Basic

/-! Clear a common denominator before comparing rationally scaled inputs to an integer-multilinear form. -/
@[expose] public section
noncomputable section
namespace Katznelson.Additive
open Finset
open Set Filter Topology Function
open TopologicalSpace


variable {I : Type} [Fintype I]
def commonDen (a : I → ℚ) : ℕ := ∏ i, (a i).den

theorem common_pos (a : I → ℚ) : 0 < commonDen a :=
  Finset.prod_pos fun i _ => (a i).den_pos

theorem integral_coords (a : I → ℚ) {D : ℕ} (h : commonDen a ∣ D) :
    ∃ z : I → ℤ, ∀ i, (z i : ℚ) = (D : ℚ)*a i := by
  have he (i : I) : ∃ c : ℤ, (c : ℚ) = (D : ℚ) * a i := by
    have ht : (a i).den ∣ D :=
      (Finset.dvd_prod_of_mem (fun j => (a j).den) (mem_univ i)).trans h
    obtain ⟨n,hn⟩ := ht
    refine ⟨(n:ℤ)*(a i).num,?_⟩
    rw [hn,Nat.cast_mul,Int.cast_mul,Int.cast_natCast,mul_comm ((a i).den : ℚ),mul_assoc,
      Rat.den_mul_eq_num]
  exact Classical.axiomOfChoice he


end Katznelson.Additive
end
