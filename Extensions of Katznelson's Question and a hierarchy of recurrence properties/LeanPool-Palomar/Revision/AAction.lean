module
public import Revision.AFiber

/-! A pair of commuting Koopman operators, with joint ergodicity kept separate. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace

abbrev Pair := ℤ × ℤ
def b (n : ℤ) : Pair := (0,n)
theorem b_add (n m : ℤ) : b (n+m) = b n + b m := by simp [b]
theorem b_zero : b 0 = 0 := rfl

structure Plane where
  X : Type
  m : MeasurableSpace X
  μ : Measure X
  prob : IsProbabilityMeasure μ
  S : Pair → X → X
  zero : ∀ x, S 0 x = x
  add : ∀ a c x, S (a+c) x = S a (S c x)
  mp : ∀ a, MeasurePreserving (S a) μ μ

attribute [instance] Plane.m Plane.prob

namespace Plane
variable (P : Plane)
abbrev H := Lp ℝ 2 P.μ
def ergodic : Prop :=
  ∀ A B : Set P.X, MeasurableSet A → MeasurableSet B → 0 < P.μ A → 0 < P.μ B →
    ∃ a, 0 < P.μ (A ∩ P.S a ⁻¹' B)
def U (a : Pair) : P.H →ₗᵢ[ℝ] P.H := Lp.compMeasurePreservingₗᵢ ℝ _ (P.mp a)

theorem u_zero (x : P.H) : P.U 0 x = x := by
  have he : P.S 0 = id := funext P.zero
  change Lp.compMeasurePreserving _ (P.mp 0) x = x
  simpa only [he] using! Lp.compMeasurePreserving_id_apply x

theorem u_add (a c : Pair) (x : P.H) : P.U (a+c) x = P.U a (P.U c x) := by
  have he : P.S (a+c) = P.S c ∘ P.S a := funext fun y => by rw [add_comm,P.add]; rfl
  change Lp.compMeasurePreserving _ (P.mp (a+c)) x = _
  simpa only [he] using! Lp.compMeasurePreserving_comp_apply x (P.mp c) (P.mp a)

theorem u_ae (a : Pair) (x : P.H) : (P.U a x : P.H) =ᵐ[P.μ] x ∘ P.S a :=
  Lp.coeFn_compMeasurePreserving x (P.mp a)
end Plane

abbrev Times := ℕ → Set ℤ
def Quiet (V : Times) (P : Plane) (x : P.H) :=
  ∀ n : ℕ → ℤ, (∀ i, n i ∈ V i) → Tendsto (fun i => P.U (b (n i)) x) atTop (𝓝 x)

def Resolves (V : Times) (P : Plane) := ∀ x : P.H, Quiet V P x → P.U (b 1) x = x

end Katznelson.Lifting.Averaging
end
