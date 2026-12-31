module

public import PCoeff.FlintTower
public import PCoeff.TraversePair
public import PCoeff.TimeShort

/-! # A successful departure with enough tower remaining gives an interior return -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed



namespace RankBand
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
open scoped Matrix
variable {k n m l : ℕ} {p : Rows (Fin k)} {x z f : Fin k → ℝ} {i j : Fin k}
  {a b c d r s t u v y : ℝ} {T : ℝ → ℝ} {U V : List (Fin k)}


namespace Harbor
open Traverse Traverse.Region
variable {q r : Rows (Fin k)} {e : Arrow (Fin k)} {M : List (Arrow (Fin k))}
  {y v : Fin k → ℝ} {N : ℕ}

namespace Flint
open Prism.Hinge.Strand Matrix
variable {w : Fin k} {A B : List (Fin k)} {g : Fin k → ℝ}


theorem inside (h : Walk p M q) (hp : p.Valid) (hw : Widths M x y)
    (hz : ∀ j, 0 < height p z j) (hc : ∀ j, height p z j ≤ 1)
    (ha : a ∈ piece q.top y i)
    (hn : n < (itinerary M i).length)
    (ht : (n:ℝ) + height p z ⬝ᵥ f < height q (undo M z) i)
    (hg : (p.iet x)^[n] a ∈ works p x f) : InTower p M f i := by
  let T := itinerary M i
  have hr := read_letter h hp hw ha
  rw [← List.take_append_drop n (itinerary M i)] at hr
  obtain ⟨b,h₁,h₂⟩ := cut_word hr
  have he := ending h₁
  rw [List.length_take,min_eq_left hn.le] at he
  rw [he] at hg
  have hv := Return.cost_cap hc (T.take n)
  rw [List.length_take,min_eq_left hn.le] at hv
  have ht' : height p z ⬝ᵥ f < cost (height p z) (T.drop n) := by
    have hh := cost_label h hp z i
    change cost _ T = _ at hh
    rw [← List.take_append_drop n T,cost_add] at hh
    linarith only [ht,hv,hh]
  obtain ⟨U,B,hU,hu,hv⟩ := (recognize hp hw.positive hz h₂ ht').mp hg
  refine ⟨T.take n,U,B,?_,hu,?_,hv⟩
  · rw [List.append_assoc,← hU,List.take_append_drop]
  intro hB
  change T.drop n = _ at hU
  rw [hU,hB,List.append_nil,cost,roof_eq hp hv] at ht'
  exact lt_irrefl _ ht'

end Flint
end Harbor
end RankBand
end PMix.Fixed
