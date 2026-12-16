module
public import Katznelson.Meets

@[expose] public section
noncomputable section
namespace Katznelson.Flag
open Function Multiplicative NilBohr NilBohr.NilSystems NilBohr.NilSystems.Components NilBohr.Alweiss

open scoped Topology Manifold ContDiff
open FiniteRotation
variable (B : Test) {P m : ℕ} {δ : ℝ} (A : OpenRotation m (Module.finrank ℝ B.M.E) δ)
  {θ : NilBohr.Alweiss.Torus A.N}


theorem finite_meets (hP : 0 < P) (hθ : Free θ) :
    ∃ (S : Set ℕ) (b : ℕ),
      (∀ r ∈ S, P < r ∧ B.q * P ∣ r ∧ r ≤ b ∧ r • θ ∈ A.O) ∧
      ∀ x : B.K, ∃ r ∈ S, B.hit x (r/B.q) := by
  choose k hk using meets B A hP hθ
  let U (y : B.K) := {x : B.K | B.hit x (P*k y)}
  obtain ⟨F,hF⟩ := isCompact_univ.elim_finite_subcover U (fun _ => B.open_hit _) (by
    intro x _
    exact Set.mem_iUnion.mpr ⟨x,(hk x).2.2⟩)
  let r (y : B.K) := B.q * (P*k y)
  refine ⟨r '' (F : Set B.K), F.sup r,?_,?_⟩
  · rintro _ ⟨y,hy,rfl⟩
    have hp : P < P * k y := lt_mul_of_one_lt_right hP (hk y).1
    have hr : P < r y := hp.trans_le (Nat.le_mul_of_pos_left _ B.pos)
    exact ⟨hr,⟨k y,(Nat.mul_assoc ..).symm⟩,Finset.le_sup hy,(hk y).2.1⟩
  intro x
  obtain ⟨y,hy,hu⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ x))
  exact ⟨r y,⟨y,hy,rfl⟩,by rw [show r y / B.q = P * k y from
    Nat.mul_div_cancel_left _ B.pos]; exact hu⟩

end Katznelson.Flag
end
