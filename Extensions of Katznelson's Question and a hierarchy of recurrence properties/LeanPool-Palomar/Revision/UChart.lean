module
public import Revision.UProposition

/-! Component parametrizations may be given up to isomorphism or even by measurable factors. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness



/-- An equivariant parametrization of a component, up to null sets. -/
structure Chart (Z Y : Process) where
  π : Z.Y → Y.Y
  measurable : Measurable π
  intertwine : ∀ n, ∀ᵐ z ∂Z.μ, π (Z.R n z) = Y.R n (π z)

theorem Chart.pre_part {Y Z : Process} (p : Chart Z Y)
    (A : Set Y.Y) (F : Set Time) (t : ℤ) :
    Z.μ (Z.Part (p.π ⁻¹' A) F t) = Z.μ (p.π ⁻¹' Y.Part A F t) := by
  apply measure_congr
  filter_upwards [ae_all_iff.mpr p.intertwine] with z hz
  apply propext
  rw [Set.mem_preimage,Z.mem,Y.mem]
  simp only [Set.mem_preimage,hz]

/-- Only the null-set test for a mixture is needed; no common choice of a
return on all components, and no measurable selection of times, is assumed. -/
def ByComponents (P : Process → Prop) (Y : Process) :=
  ∃ (I : Type) (_ : MeasurableSpace I) (ρ : Measure I) (Z : I → Process)
    (p : ∀ i, Chart (Z i) Y), (∀ᵐ i ∂ρ, P (Z i)) ∧
    ∀ A, MeasurableSet A → (Y.μ A = 0 ↔ ∀ᵐ i ∂ρ, (Z i).μ ((p i).π ⁻¹' A) = 0)

theorem by_self {P : Process → Prop} {Y : Process} (h : P Y) : ByComponents P Y := by
  let p : Chart Y Y := ⟨id,measurable_id,fun _ => Eventually.of_forall (fun _ => rfl)⟩
  refine ⟨Unit,inferInstance,Measure.dirac (),fun _ => Y,fun _ => p,
    Eventually.of_forall (fun _ => h),fun A _ => ?_⟩
  simp [p]

end Katznelson.Lifting
end
