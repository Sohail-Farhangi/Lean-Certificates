module

public import PCoeff.ClockOffset

/-! # A single bounded list of time offsets works for all histories -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Clock
open PMix.Rauzy Suspend Matrix Finset
open scoped Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {l v : List (Arrow (Fin k))}
  {x y z : Fin k → ℝ} {i j : Fin k} {a b t : ℝ} {u w : List (Fin k)}


theorem time_diff (hr : Standard r) (h : Walk p l r) (g : Walk p v r) (he : same r u w) :
    time l u + time v w = time v u + time l w := by
  obtain ⟨f,hf⟩ := g.reverse
  have hs := (offset hr h hf he).trans (offset hr g hf he).symm
  exact_mod_cast (show (time l u:ℝ) + time v w = time v u + time l w by linarith only [hs])

theorem time_lower {m : ℕ} (hm : ∀ i, m ≤ (itinerary l i).length) (hw : w ≠ []) :
    m ≤ time l w := by
  cases w with
  | nil => contradiction
  | cons i w =>
    rw [time,List.map_cons,List.sum_cons]
    exact (hm i).trans (Nat.le_add_right _ _)

theorem time_cover (hr : Standard r) (g : Walk p v r) (D : Finset (List (Fin k))) :
    ∃ N : ℕ, ∀ l, Walk p l r → ∀ m : ℕ, (∀ i, m+N ≤ (itinerary l i).length) →
      ∀ w ∈ D, w ≠ [] → ∃ n ≥ m, ∀ u ∈ D, same r u w →
        ∃ j ∈ range N, time l u = n+j := by
  let N := D.sup (time v) + 1
  have hN : ∀ u ∈ D, time v u < N := fun _ h ↦ Nat.lt_succ_of_le (Finset.le_sup h)
  refine ⟨N,fun l h m hm w hw hw' ↦ ?_⟩
  have hh := time_lower hm hw'
  have ht := hN _ hw
  refine ⟨time l w - time v w,by omega,fun u hu he ↦ ⟨time v u,mem_range.mpr (hN u hu),?_⟩⟩
  have := time_diff hr h g he
  omega

end Clock

end PMix.Fixed
