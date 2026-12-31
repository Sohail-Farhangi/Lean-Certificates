module

public import PCoeff.Peripheral
public import PMix.Increments

/-! # The exact integer time difference of two counts in a common class -/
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


def vector (u : List (Fin k)) : Fin k → ℝ := fun i ↦ (Rauzy.visits u i : ℝ)
def time (l : List (Arrow (Fin k))) (u : List (Fin k)) : ℕ :=
  (u.map fun i ↦ (itinerary l i).length).sum
def tick (l : List (Arrow (Fin k))) : Fin k → ℝ := (1 : Fin k → ℝ) ᵥ* product ℝ l
def same (r : Rows (Fin k)) (u w : List (Fin k)) :=
  height r (vector u - vector w) = 0

theorem tick_eq (l : List (Arrow (Fin k))) (i : Fin k) :
    tick l i = (itinerary l i).length := (itinerary_real _ _).symm

theorem time_eq (l : List (Arrow (Fin k))) (u : List (Fin k)) :
    (time l u : ℝ) = tick l ⬝ᵥ vector u := by
  unfold dotProduct vector
  rw [← sum_visits,time]
  simp [List.map_map,Function.comp_def,show tick l = fun i ↦ ((itinerary l i).length:ℝ) from funext (tick_eq l)]

theorem offset (hr : Standard r) (h : Walk p l r) (g : Walk r v p) (he : same r u w) :
    (time l u : ℝ) - time l w = ∑ i, undo v (vector u - vector w) i := by
  rw [time_eq,time_eq,← dotProduct_sub,tick,← dotProduct_mulVec,hr.ker_path h g he]
  simp [dotProduct]

end Clock

end PMix.Fixed
