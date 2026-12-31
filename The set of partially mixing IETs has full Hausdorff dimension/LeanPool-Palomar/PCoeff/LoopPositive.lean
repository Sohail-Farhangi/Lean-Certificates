module

public import PCoeff.Hub

/-! # Producing a single strictly positive loop -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Order
open PMix.Rauzy
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {l : List (Arrow (Fin k))} {x : Fin k → ℝ} {u : ℝ} {a b i : Fin k}
  {A B V W : List (Fin k)}

open Matrix Finset
open scoped Matrix
variable {j : Fin k} {v : List (Arrow (Fin k))}


theorem loop_finite (hp : Suspend.Standard p) (S : Finset (Fin k × Fin k)) :
    ∃ l, Walk p l p ∧ ∀ z ∈ S, 0 < product ℝ l z.1 z.2 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨[],Walk.nil _,by simp⟩
  | @insert z S _ ih =>
    obtain ⟨l,hl,h⟩ := ih
    obtain ⟨v,hv,g⟩ := all_link hp z.1 z.2
    refine ⟨l++v,hl.append hv,fun z' hz' ↦ ?_⟩
    rcases mem_insert.mp hz' with rfl|hz'
    · exact g.trans_le (entry_right _ _ _ _)
    exact (h _ hz').trans_le (entry_left _ _ _ _)

theorem loop_positive (hp : Suspend.Standard p) :
    ∃ l, Walk p l p ∧ ∀ i j, 0 < product ℝ l i j := by
  obtain ⟨l,h,g⟩ := loop_finite hp univ
  exact ⟨l,h,fun i j ↦ g (i,j) (mem_univ _)⟩

end Order

end PMix.Fixed
