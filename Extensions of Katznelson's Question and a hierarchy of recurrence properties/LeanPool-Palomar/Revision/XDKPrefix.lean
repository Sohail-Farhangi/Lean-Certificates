module
public import Revision.XDKEvents
public import Szemeredi.GraphInsert
public import Szemeredi.Bridge

/-! The usual progression as a corner of a direct-product action. -/
@[expose] public section
noncomputable section
namespace Katznelson.Steps.Bands
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace ComplexConjugate
open Lifting.Averaging Lifting.Averaging.Walsh Lifting.Averaging.Weight

open Lifting Szemeredi
variable (Z : Process)

def groupShift (s : ℕ) : PSystem s (Multiplicative ℤ) Z.Y where
  μ := Z.μ
  prob := Z.prob
  T a := Z.R (∑ i, (a i).toAdd)
  one x := by simp [Z.zero]
  mul a b x := by simp [sum_add_distrib,Z.add]
  mp _ := Z.mp _

theorem prefix_sum {s : ℕ} (i : Fin (s+1)) (a : Multiplicative ℤ) :
    ∑ j, (prefixMap i a j).toAdd = i.val*a.toAdd := by
  let f (j : ℕ) := if j < i.val then a.toAdd else 0
  have e : ∀ j : Fin s, (prefixMap i a j).toAdd = f j.val := by
    intro j
    unfold f prefixMap
    split <;> rfl
  have hc : (Finset.range s).filter (fun j => j < i.val) = Finset.range i.val := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_range]
    omega
  simp_rw [e]
  rw [← Finset.sum_range f]
  simp [f,Finset.sum_ite,hc]

theorem group_corr (s : ℕ) (A : Set Z.Y) (a : Multiplicative ℤ) :
    (groupShift Z s).corr A a = Z.μ.real (hits Z s (fun _ => A) a.toAdd) := by
  have e : (groupShift Z s).corner A a = hits Z s (fun _ => A) a.toAdd := by
    ext x
    simp only [PSystem.corner,groupShift,hits,mem_ofPred_eq,prefix_sum]
    exact ⟨fun h i hi => h ⟨i,by omega⟩, fun h i => h _ (by omega)⟩
  rw [PSystem.corr,e]
  rfl

end Katznelson.Steps.Bands
end
