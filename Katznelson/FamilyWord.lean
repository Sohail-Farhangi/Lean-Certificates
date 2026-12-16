module
public import Katznelson.FiniteMeets
public import Katznelson.GridApprox

@[expose] public section
noncomputable section
namespace Katznelson.Flag
open Function Multiplicative NilBohr NilBohr.NilSystems NilBohr.NilSystems.Components NilBohr.Alweiss

open scoped Topology Manifold ContDiff
open FiniteRotation Spin
structure FamilyWord (B : Test) (P m : ℕ) (δ : ℝ) where
  N : ℕ
  pos : 0 < N
  divides : P ∣ N
  S : Set ℕ
  finite : S.Finite
  nonempty : S.Nonempty
  hits : ∀ x : B.K, ∃ r ∈ S, B.hit x (r/B.q)
  legal : ∀ r ∈ S, P < r ∧ B.q * P ∣ r ∧ r < N
  z : ℤ → Spin
  per : Function.Periodic z N
  slow : ∀ x t : ℤ, |(t:ℝ)| ≤ P → dist (z (x+t)) (z x) < δ
  act : ∀ x : ℤ, ∀ r ∈ S, dist (z (x+(r:ℤ))) (rot (root m)*z x) < δ

/-- Proposition 6.2: a single periodic word for the whole compact
parameter space, not only a finite sample of translations. -/
theorem periodic_word (B : Test) {P m : ℕ} (hP : 0 < P) (hm : 2 ≤ m)
    {δ : ℝ} (hδ : 0 < δ) : Nonempty (FamilyWord B P m δ) := by
  obtain ⟨A⟩ := torus_rotations hm (Module.finrank ℝ B.M.E) hδ
  obtain ⟨ρ,hρ,hcont⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous A.cont) δ hδ
  have ht : 0 < (P:ℝ) := by positivity
  obtain ⟨θ,hθ,h⟩ := near_zero (show 0 < ρ/P/2 by positivity) A.N
  obtain ⟨S,b,hs,hw⟩ := finite_meets B A hP h
  have ha : ‖θ‖ < ρ/P := hθ.trans_lt (half_lt_self (by positivity))
  obtain ⟨Q,hQ,hdiv,a,ha',hz,hits⟩ := close_grid θ A.op (S := S) (B := b)
    (fun r hr => (hs r hr).2.2) ha hP
  have hf : S.Finite := (Set.finite_Iic b).subset fun r hr => (hs r hr).2.2.1
  obtain ⟨x⟩ := B.ne
  obtain ⟨r,hr,_⟩ := hw x
  refine ⟨⟨Q,by omega,hdiv,S,hf,⟨r,hr⟩,hw,?_,fun t => A.f (t • a),?_,?_,?_⟩⟩
  · exact fun d hd => ⟨(hs d hd).1,(hs d hd).2.1,(hs d hd).2.2.1.trans_lt hQ⟩
  · intro x
    simp only [add_smul,hz,add_zero]
  · intro x t hle
    apply hcont
    rw [add_smul,dist_eq_norm,add_sub_cancel_left]
    have hbound := norm_zsmul_le t a
    rw [Int.norm_eq_abs] at hbound
    exact hbound.trans_lt ((mul_le_mul_of_nonneg_right hle (norm_nonneg _)).trans_lt
      (by rw [mul_comm]; exact (lt_div_iff₀ ht).mp ha'))
  intro x d hd
  rw [add_smul,natCast_zsmul]
  exact (A.act _ (hits d hd) _).trans_lt (half_lt_self hδ)

end Katznelson.Flag
end
