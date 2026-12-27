module
public import Revision.ADRead

/-! Simultaneous PET: all tests in all systems in a finite list, including all requested pairs of shifts. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial
namespace Degree
open Weight
variable {V : Times}
def Reduces (A : Set Poly → Trial V → Prop) :=
  ∀ F : Set Poly, F.Finite → ∀ t, A F t → ∀ q : Poly,
    ∀ s : Set ℤ, s.Finite → ∀ a ∈ s, ∀ c ∈ s,
      ∃ u, A (derived F s q) u ∧ Read u.x (fun n => ⟪t.x (n+a),t.x (n+c)⟫)

def Succeeds (A : Set Poly → Trial V → Prop) (F : Set Poly) :=
  ∀ {ι : Type} [Fintype ι], ∀ t : ι → Trial V, (∀ i, A F (t i)) → Win t

theorem simultaneous (hv : Windows V) (A : Set Poly → Trial V → Prop) (red : Reduces A)
    (base : ∀ F : Set Poly, F.Finite → (∀ r ∈ F, r.natDegree = 0) →
      ∀ t, A F t → ∀ n, t.x n = t.x 0)
    (F : Set Poly) (hf : F.Finite) : Succeeds A F := by
  refine @induction_on (Succeeds A) ?_ ?_ F hf
  · intro Q hq h ι _ t ht r ε he
    obtain ⟨v,hv'⟩ := hv.inhabited r
    refine ⟨atTime v,fun _ => hv',fun i => ?_⟩
    have eh (α : Weight) : α.avg (t i).x = (t i).x 0 := by
      simp only [avg,base Q hq h _ (ht i)]
      rw [← Finset.sum_smul,α.mass,one_smul]
    have hh := (t i).ordinary.tendsto
    simp_rw [eh] at hh
    rw [eh,tendsto_nhds_unique tendsto_const_nhds hh,dist_self]
    exact he
  intro Q hq q ih ι _ t ht
  refine lift_comparison _ _ hv (fun i => (t i).m) (fun i => (t i).ordinary) ?_
  intro s hs r ε he
  let := hs.fintype
  let I := ι × s × s
  let C (x : I) (n : ℤ) := ⟪(t x.1).x (n+x.2.1.val),(t x.1).x (n+x.2.2.val)⟫
  let Z (x : I) := ⟪(t x.1).m.orbit x.2.1.val,(t x.1).m.orbit x.2.2.val⟫
  have h (x : I) : ∃ u, A (derived Q s q) u ∧ Read u.x (C x) :=
    red _ hq _ (ht x.1) q _ hs _ x.2.1.property _ x.2.2.property
  choose u hu hu' using h
  have hm : Matched C Z V :=
    (ih s hs u hu).reads (G:=fun _ => ℝ) hu' (fun x => (t x.1).gram _ _)
  obtain ⟨α,ha,ha'⟩ := hm r ε he
  exact ⟨α,ha,fun i a ha c hc => (ha' (i,⟨a,ha⟩,⟨c,hc⟩)).le⟩
end Degree

end Katznelson.Lifting.Averaging
end
