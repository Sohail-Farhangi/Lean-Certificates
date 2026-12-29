module
public import Covers.SharedValue
public import Covers.ShiftedMean

/-! At a good rank the averaged observable is close to the common reference value. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven.Device
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Gears Routing Loom Stages Spin Refreshing Belief

set_option synthInstance.maxSize 1024
variable {S : Set Profile} (D : Device S)

variable {t n : ℕ} {s : Grid} {f : C(Ambient S,ℝ)} {p : S} {ε : ℝ}

theorem compare (ht : n ≤ t) (h : ∀ x y, agree n x y → |f x - f y| ≤ ε)
    (hs : Scrubs (D.F t) s (test D.ps t f) ε)
    (x : D.X) (hp : Tempo.profile t x = Law.point p) :
    |D.sampled t s f x - D.shared t s f p (D.base x)| ≤ ε+ε := by
  obtain ⟨u,hu⟩ := D.cut_orbit t x hp
  let a : Args S := (D.past t (D.base x),Law.point p)
  refine (abs_sub_le _ (s.view (D.F t) (test D.ps t f a) (D.base x t) u) _).trans
    (add_le_add ?_ (hs a _ u 1))
  unfold sampled Grid.view
  apply avg_bounds
  intro i
  have hw := h _ _ (D.prefix_agrees ht (D.change t (s.q i) x))
  rw [hu _ (s.low i),abs_sub_comm] at hw
  exact hw

end Katznelson.Eleven.Device
end
