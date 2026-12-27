module
public import Revision.XAPi
public import Revision.XBFinite

/-! Finite degree in a finite product. -/
@[expose] public section
noncomputable section
namespace Katznelson.Additive
open Finset
open Set Filter Topology Function
open TopologicalSpace


variable {A I : Type} [AddCommGroup A] [Fintype I]
    {B : I → Type} [∀ i, AddCommGroup (B i)]

theorem finite_pi {p : A → ∀ i, B i}
    (h : ∀ i, FiniteDegree (fun x => p x i)) : FiniteDegree p := by
  choose k hk using h
  refine ⟨univ.sup k,fits_pi fun i => (hk i).raise ?_⟩
  exact Finset.le_sup (f := k) (Finset.mem_univ i)


end Katznelson.Additive
end
