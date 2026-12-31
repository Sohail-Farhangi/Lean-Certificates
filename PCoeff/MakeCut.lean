module

public import PCoeff.LoopPositive
public import PCoeff.RunEnds
public import PCoeff.PositiveCut
public import PMix.Marker

/-! # Every standard representative admits a positive cut with a clean marker -/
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


open PMix.Marker

theorem cut_of_positive (hk : 2 ≤ k) (hp : Suspend.Standard p) (hl : Walk p l p)
    (hpos : ∀ i j, 0 < product ℝ l i j) :
    ∃ A J, Return.Cut p A J ∧ Clean (A++J) := by
  obtain ⟨h,g⟩ := standard_spins hp
  obtain ⟨w,t,hw,hh,he⟩ := g.bookend
  let z := t ++ l.map Arrow.side ++ l.map Arrow.side ++ t
  obtain ⟨v,n,hn,hv,hv'⟩ := h.long (z.length+2)
  refine ⟨v++w++l,l++w,⟨hk,standard_arena hp,(hv.append hw).append hl,
    hl.append hw,fun i j ↦ (hpos i j).trans_le (entry_right _ _ _ _),
    fun i j ↦ (hpos i j).trans_le (entry_left _ _ _ _)⟩,?_⟩
  apply Clean.of_map Arrow.side
  have h₁ : (v++w++l).map Arrow.side = List.replicate n .top ++ (.bottom::t) ++
      l.map Arrow.side := by rw [List.map_append,List.map_append,hv',hh]
  rw [List.map_append,h₁,List.map_append,he]
  simpa only [z,List.append_assoc,List.cons_append] using
    clean_replicate (by decide : Side.top ≠ Side.bottom) z hn

theorem cut_exists (hk : 2 ≤ k) (hp : Suspend.Standard p) :
    ∃ A J, Return.Cut p A J ∧ Clean (A++J) := by
  obtain ⟨l,hl,h⟩ := loop_positive hp
  exact cut_of_positive hk hp hl h

end Order

end PMix.Fixed
