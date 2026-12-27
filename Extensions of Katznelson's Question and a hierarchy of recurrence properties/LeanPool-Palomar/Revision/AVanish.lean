module
public import Revision.ABessel
public import Revision.AFar

/-! Eventual orthogonality removes a term from every vector quiet on the windows. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
namespace Powers
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : Powers E) {V : Times}

def Calm (V : Times) (x : E) :=
  ∀ n : ℕ → ℤ, (∀ i, n i ∈ V i) → Tendsto (fun i => U.A (n i) x) atTop (𝓝 x)

def Gone (z : E) := ∀ᶠ i : ℤ in atTop, ⟪U.A i z,z⟫ = 0

theorem eliminate (hv : Windows V) {x z : E} (hx : U.Calm V x) (hz : U.Gone z) :
    ⟪z,x⟫ = 0 := by
  obtain ⟨M,hm⟩ := eventually_atTop.1 hz
  obtain ⟨n,hn,hd⟩ := separated (moving hv) (max M 0) (le_max_right _ _)
  exact no_pair U (hx n hn) fun i j hij => hm _ ((le_max_left _ _).trans (hd i j hij).le)
end Powers

end Katznelson.Lifting.Averaging
end
