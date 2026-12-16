module
public import Katznelson.Growth

/-! The cyclic sphere-map lemma (Appendix A). -/
@[expose] public section
noncomputable section
namespace Katznelson.Sphere
open UnitVector Spin

theorem one_dim (m : ℕ) : Nonempty (Cyclic 1 m 1) := by
  let f (x : CS 1) : Spin := ⟨joinQ (x.val 0) 0,joinQ_norm_one _ _ (by
    simpa using x.property)⟩
  refine ⟨⟨f,(joinQ_cont (coord 0) continuous_const).subtype_mk _,?_⟩⟩
  intro a _ x
  apply Subtype.ext
  rw [one_smul,rot_join]
  change joinQ (ch 1 a * x.val 0) 0 = joinQ (ch 1 a * x.val 0) (ch 1 a * 0)
  rw [mul_zero]

theorem induction_map {d : ℕ} (hd : 0 < d) (m : ℕ) (hm : 0 < m) :
    ∃ n : ℕ, Nonempty (Cyclic d (m * m^n) (m^n)) := by
  induction d,hd using Nat.le_induction generalizing m with
  | base => exact ⟨0,by simpa using one_dim m⟩
  | succ d hd ih =>
    obtain ⟨n,⟨F⟩⟩ := ih (m^4) (by positivity)
    obtain ⟨B⟩ := bridge_exists hm
    refine ⟨3 + 4*n,?_⟩
    rw [pow_add,pow_mul,← mul_assoc,show m*m^3 = m^4 by ring]
    exact grow hd B F

theorem root_link {m k : ℕ} (hm : 0 < m) (hk : 0 < k) :
    k • root (m*k) = root m := by
  rw [root,root,← AddCircle.coe_nsmul,nsmul_eq_mul,Nat.cast_mul]
  congr 1
  field_simp

/-- Lemma A.1, with the entire torsion action available in induction_map. -/
theorem cyclic_sphere {d m : ℕ} (hd : 0 < d) (hm : 2 ≤ m) :
    ∃ s : ℕ, m ∣ s ∧ (∃ r : ℕ, 0 < r ∧ s = m^r) ∧
      ∃ f : CS d → Spin, Continuous f ∧
        ∀ x, f (turn (root s) x) = rot (root m) * f x := by
  have hmp : 0 < m := by omega
  obtain ⟨n,⟨F⟩⟩ := induction_map hd m hmp
  refine ⟨m * m^n,dvd_mul_right _ _,⟨n+1,by omega,(pow_succ' _ _).symm⟩,F.f,F.cont,?_⟩
  intro x
  rw [F.equiv _ (root_order (by positivity)),root_link hmp (by positivity)]

end Katznelson.Sphere
end
