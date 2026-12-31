module

public import PCoeff.TroveSpent
public import PMix.RauzyWords

/-! # A later column fits into every letter it visits -/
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

namespace Bank
open Prism Region
variable {D T K E R : ℝ} {h g : Fin k → ℝ}


namespace Trove
variable {F₀ : Fin k → ℝ}


theorem letter (hv : w ∈ e.word i) : w = i ∨ i = e.loser ∧ w = e.winner := by
  obtain ⟨m,_,rfl⟩ := List.mem_map.mp hv
  by_cases hi : i = e.loser
  · subst i
    cases hs : e.side <;> by_cases hm : m = 0 <;>
      simp [Arrow.label,hm,Arrow.entry,Arrow.exit,hs]
  simp [Arrow.label,hi]

theorem fits (hl : Walk p l q) (hw : Widths l x y) (hv : w ∈ itinerary l i) :
    y i ≤ x w := by
  induction hl generalizing x w with
  | nil =>
    obtain rfl := hw.2
    rw [List.mem_singleton.mp hv]
  | @cons p r q a l h hl ih =>
    obtain ⟨u,hu,hy⟩ := hw
    obtain ⟨m,hm,hm'⟩ := List.mem_flatMap.mp hv
    refine (ih hy hm).trans ?_
    rcases letter hm' with rfl|⟨rfl,rfl⟩
    · exact width_mono (l:=[a]) (x:=x) (y:=u) ⟨u,hu,(h.width_iff.mp hu).1,rfl⟩ _
    rw [hu.2.2.2 _ h.1.symm]
    exact hu.2.1.le

end Trove
end Bank
end Traverse
end PMix.Fixed
