module
public import Covers.EditSlot

/-! Uniform replacement for a single slot; the remaining spin values are parameters. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven.Refreshing
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Stages Spin Finset

variable {F : Refresh} {m : ℕ} {M δ ε : ℝ}

def Traced (M δ ε : ℝ) (f : Locks → ℝ) :=
  Continuous f ∧ (∀ x, |f x| ≤ M) ∧
    ∀ k l : Locks, (∀ i, dist (k i) (l i) < δ) → |f k - f l| ≤ ε/4

theorem extra_view (a : Slot) (hm : 0 < m) (d : Dial) (k l : Locks)
    (h : ∀ b, b ≠ a → k b = l b) (f : Locks → ℝ) :
    (extra a m hm).view F f d k =
      avg (fun j : Fin m => f (tweak (l * fill F d) a (k a * F (d (slotNo a)+j.val • root m)))) := by
  change avg (fun j : Fin m => f (k * fill F (d + tick a (j.val • root m)))) = _
  simp_rw [tick_eq d F a k l h]

theorem extra_bound (hd : 0 < δ) (hm : 0 < m) (he : Even F m M δ ε)
    (a : Slot) {f : Locks → ℝ} (hf : Traced M δ ε f) (d : Dial)
    {k l : Locks} (h : ∀ b, b ≠ a → k b = l b) :
    |(extra a m hm).view F f d k - (extra a m hm).view F f d l| ≤ ε := by
  rw [extra_view a hm d k l h,extra_view a hm d l l (fun _ _ => rfl)]
  apply he (f ∘ tweak (l * fill F d) a) (hf.1.comp (tweak_cont _ _)) (fun _ => hf.2.1 _)
  intro x y hxy
  apply hf.2.2
  intro i
  unfold tweak
  split
  · exact hxy
  simpa using hd

end Katznelson.Eleven.Refreshing
end
