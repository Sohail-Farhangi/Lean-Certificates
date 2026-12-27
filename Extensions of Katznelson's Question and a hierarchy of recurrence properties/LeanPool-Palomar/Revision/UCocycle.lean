module
public import Revision.UTurn

/-! Cocycles, positive tests, and the attainable configurations of (16.2). -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace RegisterAction
open scoped Pointwise
variable {K : Type} [TopologicalSpace K] [Group K] {Z : Process}

structure Cocycle (Z : Process) (K : Type) [TopologicalSpace K] [Group K] where
  C : ℤ → Z.Y → K
  meas : ∀ t U, IsOpen U → MeasurableSet (C t ⁻¹' U)
  add : ∀ t s z, C (t+s) z = C t (Z.R s z) * C s z
  rich : ∀ B D, Z.Pos B → Z.Pos D → ∀ U : Set K, IsOpen U → U.Nonempty →
    ∃ j : ℤ, ∃ E, Z.Pos E ∧ ∀ z ∈ E, z ∈ B ∧ Z.R j z ∈ D ∧ C j z ∈ U

namespace Cocycle
variable (α : Cocycle Z K) (A : Register)

theorem zero (z : Z.Y) : α.C 0 z = 1 := by
  have h := α.add 0 0 z
  rw [zero_add,Z.zero] at h
  exact (mul_left_cancel (show α.C 0 z * 1 = α.C 0 z * α.C 0 z by rwa [mul_one])).symm

theorem slide (t k : ℤ) (z : Z.Y) :
    α.C t (Z.R k z) = α.C k (Z.R t z) * α.C t z * (α.C k z)⁻¹ := by
  apply eq_mul_inv_of_mul_eq
  rw [← α.add,← α.add,add_comm]

def sample (t : ℤ) (z : Z.Y) : Array A K := fun a => α.C (A.time a t) z
def normalize (x : Array A K) : Array A K := fun a => x a * (x 0)⁻¹

def Result (B : Set Z.Y) (F : Set A.Row) (t : ℤ) (U : Set (Array A K)) :=
  ∃ E, Z.Pos E ∧ ∀ z ∈ E, z ∈ B ∧ (∀ a ∈ F, Z.R (A.time a t) z ∈ B) ∧ α.sample A t z ∈ U

def Attain (p : Ultra) : Set (Array A K) :=
  {x | ∀ B, Z.Pos B → ∀ F : Set A.Row, F.Finite →
    ∀ U ∈ 𝓝 (normalize A x), ∀ᶠ t in baseF p, α.Result A B F t U}

variable [IsTopologicalGroup K]
theorem normalize_cont : Continuous (normalize A (K := K)) :=
  continuous_pi fun a => (continuous_apply a).mul (continuous_apply 0).inv

theorem attainable_closed (p : Ultra) : IsClosed (α.Attain A p) := by
  apply isClosed_of_closure_subset
  intro x hx B hb F hf U hu
  obtain ⟨y,hy,h⟩ := mem_closure_iff_nhds.mp hx _
    ((normalize_cont A).continuousAt (eventually_eventually_nhds.mpr hu))
  exact h B hb F hf U hy

end Cocycle

end RegisterAction

end Katznelson.Lifting
end
