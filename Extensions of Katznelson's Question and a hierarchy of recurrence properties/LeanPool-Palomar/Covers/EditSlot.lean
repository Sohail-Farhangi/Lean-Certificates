module
public import Covers.OneGrid
public import Covers.GSample

/-! A single independent coordinate may be replaced up to the chosen averaging tolerance. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven.Refreshing
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Stages Spin Finset

def tweak (k : Locks) (a : Slot) (z : Spin) : Locks :=
  fun b => if b = a then z else k b

theorem tweak_cont (k : Locks) (a : Slot) : Continuous (tweak k a) := by
  apply continuous_pi
  intro b
  by_cases h : b = a
  · simp only [tweak,ite_eq_left h]; exact continuous_id
  simp only [tweak,ite_eq_right h]; exact continuous_const

theorem tick_eq (d : Dial) (F : Refresh) (a : Slot) (k l : Locks) (h : ∀ b, b ≠ a → k b = l b)
    (t : Torus) :
    k * fill F (d + tick a t) =
    tweak (l * fill F d) a (k a * F (d (slotNo a)+t)) := by
  funext b
  rw [Pi.mul_apply,fill,Pi.add_apply,tick,tweak]
  by_cases he : b = a
  · subst b
    simp
  rw [ite_eq_right (show slotNo b ≠ slotNo a from fun h' => he (slotNo_inj h')),ite_eq_right he,add_zero,h _ he]
  rfl

end Katznelson.Eleven.Refreshing
end
