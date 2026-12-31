module

public import PCoeff.ClockOpen
public import PCoeff.ClockRead
public import PCoeff.ClockCover

/-! # Distinct itineraries of the same absolute class cannot overlap -/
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

namespace Score
variable {D : Finset (List (Fin k))}


theorem follows_same_time (hp : p.Valid) (hx : ∀ j, 0 < x j)
    (h : follows p x u a b) (g : follows p x w a t) (he : time l u = time l w) :
    u = w := by
  induction u generalizing w a with
  | nil =>
    cases w with
    | nil => rfl
    | cons j w =>
      have hh : 1 ≤ time l (j::w) := time_lower (fun i ↦ itinerary_pos _ i) (by simp)
      rw [← he] at hh
      simp [time] at hh
  | cons i u ih =>
    cases w with
    | nil =>
      have hh : 1 ≤ time l (i::u) := time_lower (fun j ↦ itinerary_pos _ j) (by simp)
      rw [he] at hh
      simp [time] at hh
    | cons j w =>
      rw [follows] at h g
      have hi := piece_unique hx h.1 g.1 (hp.2.2 i).1 (hp.2.2 j).1
      subst j
      simp only [time,List.map_cons,List.sum_cons,add_right_inj] at he
      exact congrArg (List.cons i) (ih h.2 g.2 he)

theorem same_pair (hu : same r u w) {v : List (Fin k)} (hv : same r v w) :
    same r u v := by
  unfold same at *
  rw [show vector u - vector v = (vector u - vector w) - (vector v - vector w) by abel]
  change row r _ = _
  rw [map_sub]
  change height r _ - height r _ = _
  rw [hu,hv,sub_self]

end Score

end Clock

end PMix.Fixed
