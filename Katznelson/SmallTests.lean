module
public import Katznelson.Dynamics

/-! The sharp finite examples at the first two dimensions. -/
@[expose] public section
namespace Katznelson

theorem torus_half (x : Torus) : ‖x‖ ≤ (1:ℝ)/2 := by
  simpa only [abs_one] using AddCircle.norm_le_half_period 1 (x := x) one_ne_zero

theorem double_at_half {x : Torus} (h : ¬ ‖x‖ < (1:ℝ)/2) :
    (2 : ℕ) • x = 0 := by
  have he := (torus_half x).antisymm (not_lt.mp h)
  clear h
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk_surjective x
  change ‖(a : Torus)‖ = (1:ℝ)/2 at he
  change (2 : ℕ) • (a : Torus) = 0
  rw [AddCircle.norm_eq] at he
  generalize round ((1 : ℝ)⁻¹ * a) = z at he
  rw [← torus_sub_integer a z,← AddCircle.coe_nsmul, nsmul_eq_mul]
  apply (AddCircle.coe_eq_zero_iff _).2
  rcases (abs_eq (by norm_num : 0 ≤ (1:ℝ)/2)).mp he with h | h
  · exact ⟨1, by norm_num; linarith⟩
  · exact ⟨-1, by norm_num; linarith⟩

theorem tests_one : Tests {1} 1 1 := by
  intro α
  refine ⟨1,rfl,by decide,fun j => ?_⟩
  rw [one_smul]
  linarith [torus_half (α j)]

theorem tests_two : Tests {1,2,4} 2 (1/2) := by
  intro α
  by_contra hn
  have bad (n : ℕ) (h : n ∈ ({1,2,4} : Set ℕ)) (hp : 0 < n) :
      ∃ i, ¬ ‖n • α i‖ < (1:ℝ)/2 :=
    not_forall.mp (fun hh => hn ⟨n,h,hp,hh⟩)
  obtain ⟨i,hi⟩ := bad 1 (by simp) (by decide)
  obtain ⟨j,hj⟩ := bad 2 (by simp) (by decide)
  obtain ⟨k,hk⟩ := bad 4 (by simp) (by decide)
  rw [one_smul] at hi
  have h2 := double_at_half hi
  have h4 (l : Fin 2) (hl : (2:ℕ) • (2:ℕ) • α l = 0) : (4:ℕ) • α l = 0 := by
    rw [← mul_smul] at hl
    exact hl
  have ij : i ≠ j := by
    rintro rfl
    rw [h2] at hj
    norm_num at hj
  have ik : i ≠ k := by
    rintro rfl
    rw [h4 i (by rw [h2,smul_zero])] at hk
    norm_num at hk
  have jk : j ≠ k := by
    rintro rfl
    rw [h4 j (double_at_half hj)] at hk
    norm_num at hk
  omega

theorem example_one : Colorable {1} 2 := by
  refine ⟨fun x => ⟨(x % 2).toNat,by omega⟩,?_⟩
  rintro n (rfl : n = 1) hp x hx
  have he := congrArg Fin.val hx
  change ((x+(1 : ℕ)) % 2).toNat = (x % 2).toNat at he
  omega

theorem example_two : Colorable {1,2,4} 3 := by
  refine ⟨fun x => ⟨(x % 3).toNat,by omega⟩,?_⟩
  intro n hn hp x hx
  have he := congrArg Fin.val hx
  change ((x+n) % 3).toNat = (x % 3).toNat at he
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
  omega

end Katznelson
