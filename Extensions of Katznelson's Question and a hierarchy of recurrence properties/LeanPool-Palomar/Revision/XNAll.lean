module
public import Revision.XNReturn

/-! One time for any finite family, even on different nilmanifolds at different points and with different signed polynomials. -/
@[expose] public section
noncomputable section
namespace Katznelson.Revised.PolynomialReturns
open Finset
open Set Filter Topology Function
open TopologicalSpace

open NilBohr Arithmetic NilSystems Polynomial

def FullNil (R : Set ℕ) : Prop :=
  ∀ {ι : Type} [Finite ι] (Y : ι → Type) [∀ i, TopologicalSpace (Y i)]
    (T : ∀ i, Y i ≃ₜ Y i), (∀ i, IsNil (Y i) (T i)) →
    ∀ (y : ∀ i, Y i) (V : ∀ i, Set (Y i)), (∀ i, IsOpen (V i)) → (∀ i, y i ∈ V i) →
    ∀ p : ι → ℤ → ℤ, (∀ i, Centered (p i)) →
    {r : ℕ | r ∈ R ∧ ∀ i, ((T i) ^ p i r) (y i) ∈ V i}.Infinite

theorem full {R : Set ℕ} (h : NilBohrRecurrent R) : FullNil R := by
  intro ι _ Y τ T ht y V ho hy p hp
  let B : ι → Set ℕ := fun i => {r | ((T i) ^ p i (r:ℤ)) (y i) ∈ V i}
  have hb : (⋂ i, B i) ∈ arithmeticFilter :=
    iInter_mem.mpr (fun i => signed (ht i) (ho i) (hy i) (hp i))
  apply (nil_infinite h hb).mono
  rintro r ⟨hr,h'⟩
  exact ⟨hr,fun i => Set.mem_iInter.mp h' i⟩


end Katznelson.Revised.PolynomialReturns
end
