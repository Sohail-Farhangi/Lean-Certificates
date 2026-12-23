module
public import Witness.Concepts
public import Witness.RotorMotion
/-! Distality for all integer iterates, not just for the positive
times in the chosen set. -/
@[expose] public section
noncomputable section
namespace Witness.Torus
open MeasureTheory Set Filter Metric
open scoped Topology

def Keeps (f : Square → Square) : Prop :=
  ∀ p q, dist (f p).1 (f q).1 = dist p.1 q.1 ∧
    (p.1 = q.1 → dist (f p).2 (f q).2 = dist p.2 q.2)

theorem keeps_advance (a b : C1) (g : C(C1,ℝ)) (n : ℕ) :
    Keeps (advance (rotor a b g) n) := by
  intro p q
  rw [rotor_iterate,rotor_iterate]
  refine ⟨dist_add_right _ _ _,?_⟩
  dsimp only
  intro h
  rw [h,dist_add_right]

theorem keeps_inverse {T : Dyn Square} {n : ZZ} (h : Keeps (T.act n)) :
    Keeps (T.act n⁻¹) := by
  intro p q
  obtain ⟨h₁,h₂⟩ := h (T.act n⁻¹ p) (T.act n⁻¹ q)
  have hr (x) : T.act n (T.act n⁻¹ x) = x := by simpa using undo T n⁻¹ x
  rw [hr,hr] at h₁ h₂
  refine ⟨h₁.symm,fun he => (h₂ ?_).symm⟩
  rw [he,dist_self] at h₁
  exact dist_eq_zero.mp h₁.symm

theorem keeps_all (a b : C1) (g : C(C1,ℝ)) (n : ZZ) :
    Keeps ((rotor a b g).act n) := by
  obtain ⟨z,rfl⟩ := Multiplicative.ofAdd.surjective n
  cases z with
  | ofNat n => exact keeps_advance a b g n
  | negSucc n =>
    exact keeps_inverse (T := rotor a b g) (n := atTime (n+1))
      (keeps_advance a b g (n+1))

theorem distal (a b : C1) (g : C(C1,ℝ)) : Distal (rotor a b g) := by
  intro p q h
  by_cases h1 : p.1 = q.1
  · have h2 : p.2 ≠ q.2 := fun he => h (Prod.ext h1 he)
    refine ⟨_,dist_pos.mpr h2,fun n => ?_⟩
    rw [Prod.dist_eq,← (keeps_all a b g n p q).2 h1]
    exact le_max_right _ _
  · refine ⟨_,dist_pos.mpr h1,fun n => ?_⟩
    rw [Prod.dist_eq,← (keeps_all a b g n p q).1]
    exact le_max_left _ _
end Witness.Torus
