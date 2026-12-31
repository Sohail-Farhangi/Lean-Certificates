module

public import PCoeff.ChartCost

/-! # An attained minimum over finitely many induced sections -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed


namespace Prism
open Peak Return Hinge.Strand PMix.Lineage
open scoped Classical
variable {k n : ℕ} {π : Equiv.Perm (Fin k)}

/-- Include a known solitary reversal chart so the family is nonempty
independently of the choice of representative charts for the orders. -/
def candidates (T : Shining (Fin.revPerm (n := k)))
    (G : ∀ i : Peak.Index k, Shining i.val) : Set ℝ :=
  insert (chartCost T) {c | ∃ i, Solitary (G i).row ∧ chartCost (G i) = c}

theorem finite_candidates (T : Shining (Fin.revPerm (n := k)))
    (G : ∀ i : Peak.Index k, Shining i.val) :
    (candidates T G).Finite := by
  apply Set.Finite.insert
  exact (Set.finite_range (fun i ↦ chartCost (G i))).subset
    (by rintro c ⟨i,_,rfl⟩; exact mem_range_self i)

theorem minimum_cost (hk : 4 ≤ n+2)
    (T : Shining (Fin.revPerm (n := n+2))) (hs : Solitary T.row) (ht : Peak.Symmetric T)
    (G : ∀ i : Peak.Index (n+2), Shining i.val) (hg : ∀ i, Peak.Symmetric (G i)) :
    ∃ c : ℝ, IsLeast (candidates T G) c ∧ 0 < c ∧
      ∀ g, Expansion (n+2) (P (n+2) g) c ∧ Expansion (n+2) (D (n+2) g) c := by
  obtain ⟨c,hm,hmin⟩ := Set.exists_min_image (candidates T G) id
    (finite_candidates T G) ⟨chartCost T, Set.mem_insert ..⟩
  have hl : IsLeast (candidates T G) c := ⟨hm, fun _ hy ↦ hmin _ hy⟩
  have h : 0 < c ∧ AtMost (n+2) (D (n+2) true) c := by
    rcases hm with rfl | ⟨i,hi,rfl⟩
    · have hb := chartBudget T hk ht hs
      exact ⟨hb.1,hb.2.2⟩
    · have hb := chartBudget (G i) hk (hg i) hi
      exact ⟨hb.1,hb.2.2⟩
  refine ⟨c,hl,h.1,Peak.global_losses (fun i ↦ (G i).toMark.orders)
    (fun i ↦ (G i).earlier) h.1 hk ?_ h.2⟩
  intro i
  apply (chartSection (G i)).upper_loss _ hk (G i).upper
  intro t ht' htc
  by_cases hi : Solitary (G i).row
  · have hle : c ≤ chartCost (G i) := hl.2 (Or.inr ⟨i,hi,rfl⟩)
    exact (chartBudget (G i) hk (hg i) hi).2.1 t ht' (htc.trans_le hle)
  exact (omitted (G i) hk (abundant_of_not_solitary (G i) hk hi) h.1 h.2).2.1 t ht' htc

end Prism
end PMix.Fixed
