module

public import PCoeff.PlantPlace
public import PCoeff.Section

/-! # Free words with an arbitrary finite set of safe inclusions -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}

open Real Pressure PMix.Tree
open scoped Classical
namespace Plant
variable {α ι : Type} [Fintype ι] {G : Gauge α} {p ε : ℝ} {n : ℕ}

open Site Charts
variable (F : Free G p ι) (S : ℕ → Option (Bundle α))


variable {X : Type} {W : Window α X}

def safe (W : Window α X) : Set (Bundle α) := {w | w.word ∈ W.safe w.len}

def freeBundle {n : ℕ} (hn : 0 < n) (u : Word α n) : Bundle α := ⟨n,hn,u⟩

theorem choose (h : Enough G W p) (q : ℕ) (hq : 0 < q) :
    ∀ᶠ n in atTop, ∀ U : Finset (Word α (n*q)), (U : Set _) ⊆ W.safe (n*q) →
    ∃ (ι : Type) (inst : Fintype ι) (F : @Free α G p ι inst), F.len = n*q ∧
      (∀ i, F.item i ∈ safe W) ∧ ∀ u ∈ U, ∃ i, List.ofFn (F.item i).word = List.ofFn u := by
  filter_upwards [h q hq,eventually_gt_atTop 0] with n hn hn0 U hU
  obtain ⟨s,hs,hm⟩ := hn
  let V := s ∪ U
  have hv : 1 < ∑ u ∈ V, G.wt p u :=
    hm.trans_le (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_union_left)
      (fun _ _ _ ↦ (G.wt_pos _ _).le))
  let T := dictionary G p V (Nat.mul_pos hn0 hq) hv
  refine ⟨V,inferInstance,T,rfl,fun i ↦ ?_,fun u hu ↦ ?_⟩
  · exact Or.elim (Finset.mem_union.mp i.property) (fun h ↦ hs h) (fun h ↦ hU h)
  exact ⟨⟨u,Finset.mem_union_right _ hu⟩,rfl⟩

end Plant


end Radial

end PMix.Fixed
