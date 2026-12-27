module
public import Revision.XGMeets

/-! Compactness gives one finite set of legal times for every pair (parameter, frequency vector). -/
@[expose] public section
noncomputable section
namespace Katznelson.Flag
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Function Multiplicative NilBohr NilBohr.NilSystems NilBohr.NilSystems.Components NilBohr.Alweiss
open scoped Topology Manifold ContDiff
open FiniteRotation Spin
variable (B : Test) {P m j : ℕ} {δ : ℝ} (A : OpenRotation m (Module.finrank ℝ B.M.E+j) δ)
  {θ : NilBohr.Alweiss.Torus A.N}

def Both (S : Set ℕ) (j : ℕ) (ε : ℝ) : Prop :=
  ∀ (x : B.K) (β : Fin j → UnitAddCircle), ∃ r ∈ S, B.hit x (r/B.q) ∧ ∀ i, ‖r • β i‖ < ε

theorem finite_both (hP : 0 < P) (hθ : Free θ) {ε : ℝ} (he : 0 < ε) :
    ∃ (S : Set ℕ) (b : ℕ),
      (∀ r ∈ S, P < r ∧ B.q * P ∣ r ∧ r ≤ b ∧ r • θ ∈ A.O) ∧ Both B S j ε := by
  let Y := B.K × (Fin j → UnitAddCircle)
  choose k hk using (fun y : Y => joint_meets B A hP hθ y.1 y.2 he)
  let r (y : Y) := B.q * (P*k y)
  let U (y : Y) := {z : Y | B.hit z.1 (P*k y) ∧ ∀ i, ‖r y • z.2 i‖ < ε}
  have hu (y : Y) : IsOpen (U y) := by
    change IsOpen ({z : Y | B.hit z.1 (P*k y)} ∩ {z : Y | ∀ i, ‖r y • z.2 i‖ < ε})
    refine IsOpen.inter ((B.open_hit (P*k y)).preimage continuous_fst) ?_
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt ((((continuous_apply i).comp continuous_snd).nsmul (r y)).norm) continuous_const
  obtain ⟨F,hF⟩ := isCompact_univ.elim_finite_subcover U hu
    (fun y _ => Set.mem_iUnion.mpr ⟨y,(hk y).2.2⟩)
  refine ⟨r '' (F : Set Y), F.sup r,?_,?_⟩
  · rintro _ ⟨y,hy,rfl⟩
    have hp : P < P * k y := lt_mul_of_one_lt_right hP (hk y).1
    have hr : P < r y := hp.trans_le (Nat.le_mul_of_pos_left _ B.pos)
    exact ⟨hr,⟨k y,(Nat.mul_assoc ..).symm⟩,Finset.le_sup hy,(hk y).2.1⟩
  intro x β
  obtain ⟨y,hy,hu'⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ (α:=Y) (x,β)))
  exact ⟨r y,⟨y,hy,rfl⟩,by rw [show r y / B.q = P * k y from
    Nat.mul_div_cancel_left _ B.pos]; exact hu'.1,hu'.2⟩


end Katznelson.Flag
end
