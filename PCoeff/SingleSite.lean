module

public import PCoeff.SiteAppend

/-! # One-site projections and roofs -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}

open Real Pressure
open scoped Classical
variable {ι α : Type} {G : Gauge α} {p : ℝ}

namespace Site
variable {D : ι → Site α} {e : ι → ℝ} {x : Choices D} {l : List ι}


theorem run_one {β : Sort*} (f : ∀ {q}, Word α q → β) (x : Choices D) (i : ι) :
    f (run D x [i]) = f ((D i).word (x i)) := by
  apply congr_word
  have he : List.ofFn (run D x []) = [] := by
    apply List.eq_nil_of_length_eq_zero
    rw [List.length_ofFn]
    rfl
  exact (List.ofFn_fin_append ((D i).word (x i)) (run D x [])).trans (by rw [he,List.append_nil])

theorem run_roof (G : Gauge α) (x : Choices D) (l m : List ι) :
    G.roof _ (run D x (l ++ m)) ≤ G.roof _ (run D x l) + G.roof _ (run D x m) := by
  rw [run_append (fun w ↦ G.roof _ w)]
  exact G.add _ _

end Site

end Radial

end PMix.Fixed
