module
public import Katznelson.Tests

/-! Section 4: any one positive distance and the three distances 1, 2, 4, including the exact chromatic numbers. -/
@[expose] public section
noncomputable section
namespace Katznelson.Examples
open Finset

theorem single_distance {r : ℕ} (hr : 0 < r) :
    FiniteTest 1 {r} ∧ ChromaticNumber {r} 2 := by
  have hf : FiniteTest 1 {r} := by
    refine ⟨Set.finite_singleton _,fun α => ⟨r,rfl,hr,fun i => ?_⟩⟩
    exact (torus_half _).trans_lt (by norm_num)
  refine ⟨hf,⟨?_,fun k hk => lower_finite (d:=1) (by decide) k (by omega) {r} hf⟩⟩
  refine ⟨fun i => ⟨((i/r)%2).toNat,by omega⟩,?_⟩
  rintro n (rfl : n = r) _ i h
  have he := congrArg Fin.val h
  change (((i+n)/n)%2).toNat = ((i/n)%2).toNat at he
  rw [Int.add_ediv_of_dvd_right (dvd_refl _),Int.ediv_self (by omega)] at he
  omega

theorem three_distances :
    FiniteTest 2 {1,2,4} ∧ ChromaticNumber {1,2,4} 3 := by
  have hf : FiniteTest 2 {1,2,4} := ⟨by simp,by simpa using tests_two⟩
  exact ⟨hf,example_two,fun k hk => lower_finite (d:=2) (by decide) k (by omega) _ hf⟩

end Katznelson.Examples
end
