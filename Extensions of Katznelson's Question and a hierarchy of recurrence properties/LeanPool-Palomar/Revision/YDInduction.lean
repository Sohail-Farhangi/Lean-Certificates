module
public import Revision.YDDown

/-! PET induction simultaneously for all tests, without restrictions on constant coefficients. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial
namespace FinitePattern

theorem induction_on {P : Set Poly → Prop}
    (init : ∀ F : Set Poly, F.Finite → (∀ r ∈ F, r.natDegree = 0) → P F)
    (step : ∀ F : Set Poly, F.Finite → ∀ q : Poly,
      (∀ D : Set (Polynomial ℤ), D.Finite → P (derived F D q)) → P F)
    (F : Set Poly) (hf : F.Finite) : P F := by
  classical
  let R : Multiset ℕ → Prop := fun ns =>
    ∀ M : Multiset Tag, degrees M = ns → Valid M →
      ∀ Q : Set Poly, Q.Finite → Covered M Q → P Q
  have hh : ∀ ns, R ns := by
    intro n₀
    refine Multiset.wellFounded_isDershowitzMannaLT.induction (C := R) n₀ ?_
    intro ns ih M he hv Q hq hc
    subst ns
    by_cases hn : M = 0
    · subst M
      apply init Q hq
      intro r hr
      rcases hc _ hr with h | ⟨u,hu,_⟩
      · exact h
      simp at hu
    obtain ⟨v,N,rfl,hmin⟩ := minimum hn
    apply step Q hq v.2
    intro D hd
    obtain ⟨M',hv',hc',hh'⟩ := down hv hmin hc hq hd
    exact ih _ hh' M' rfl hv' _ (df_finite hq hd _) hc'
  obtain ⟨M,hv,hc,_⟩ := flex hf (hf.toFinset.sup natDegree)
    (fun _ h => Finset.le_sup (f:=natDegree) (hf.mem_toFinset.mpr h))
  exact hh (degrees M) M rfl hv F hf hc

end FinitePattern

end Katznelson.Lifting.Averaging
end
