module

public import PCoeff.TraverseStack

/-! # Counting failures across a tower decomposition -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Traverse
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock Matrix
open scoped Matrix Classical
variable {k n m : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {i j o w : Fin k}
  {x y z f τ : Fin k → ℝ} {A B U : List (Fin k)}
  {a b c d s t u : ℝ} {G F : Set ℝ}


theorem fail_stack (h : Walk p l r) (hp : p.Valid) (hw : Widths l y x)
    (f : Fin k → ℝ) :
    fails p y f = ⋃ i, stack p r l y x f i := by
  ext t
  constructor
  · intro ht
    obtain ⟨i,n,hn,a,ha,rfl⟩ := h.reach hp hw ht.1
    exact mem_iUnion.mpr ⟨i,mem_iUnion₂.mpr
      ⟨n,Finset.mem_range.mpr hn,a,⟨ha,ht⟩,rfl⟩⟩
  intro ht
  obtain ⟨i,hi⟩ := mem_iUnion.mp ht
  obtain ⟨n,_,a,ha,rfl⟩ := mem_iUnion₂.mp hi
  exact ha.2

theorem count (h : Walk p l r) (hp : p.Valid) (hw : Widths l y x)
    (hy : Normalized y) (f : Fin k → ℝ) :
    missed p y f = ∑ i, ∑ n ∈ Finset.range (itinerary l i).length,
      volume.real (bad p r y x f i n) := by
  have hn : missed p y f = μ.real (fails p y f) := by
    have hs : fails p y f ⊆ Ico (0:ℝ) 1 := by
      rw [← hy.2]
      exact sdiff_subset
    rw [missed,μ,measureReal_def,measureReal_def,Measure.restrict_apply (fails_meas hp hy.1 f),
      inter_eq_self_of_subset_left hs]
  have hc := stack_mass h hp hw hy f
  rw [hn,fail_stack h hp hw,measureReal_iUnion_fintype _ (fun i ↦ (hc i).1)]
  · exact Finset.sum_congr rfl fun i _ ↦ (hc i).2
  intro i j hij
  apply Set.disjoint_left.mpr
  intro t ht hu
  obtain ⟨a,ha,h₁⟩ := mem_iUnion₂.mp ht
  obtain ⟨b,hb,h₂⟩ := mem_iUnion₂.mp hu
  have hd := h.level_disjoint hp hw (i:=i) (j:=j) (Finset.mem_range.mp ha)
    (Finset.mem_range.mp hb) (fun he ↦ hij (congrArg Prod.fst he))
  exact Set.disjoint_left.mp hd (floor_sub _ _ _ _ _ _ _ h₁) (floor_sub _ _ _ _ _ _ _ h₂)

end Traverse
end PMix.Fixed
