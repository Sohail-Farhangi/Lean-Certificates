module
public import Covers.Rewind
public import Covers.Pulse

/-! All sampling translations preserve the past and the incoming state. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven.Device
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Gears Routing Loom Stages Spin Refreshing Belief

set_option synthInstance.maxSize 1024
variable {S : Set Profile} (D : Device S)

def modulate (t : ℕ) (q : Dial) : Deck := fun i => if i = t then q else 0

theorem mod_valid (t : ℕ) (q : Dial) : FiniteAt (t+1) (modulate t q) :=
  fun _ h => ite_eq_right (Nat.ne_of_gt h)

def change (t : ℕ) (q : Dial) (x : D.X) := D.L.act (t+1) _ (mod_valid t q) x

theorem change_keeps {B : Tempo D} {μ : ProbabilityMeasure D.X}
    (h : B.flow.InvariantLaw μ) (t : ℕ) (q : Dial) :
    MeasurePreserving (D.change t q) (μ:Measure D.X) μ :=
  B.E.stable h (g:=D.L.turn _ _ (mod_valid t q)) ⟨_,_,_,rfl⟩

theorem change_embedding (t : ℕ) (q : Dial) : MeasurableEmbedding (D.change t q) :=
  (D.L.turn _ _ (mod_valid t q)).home.measurableEmbedding

theorem change_past (t : ℕ) (q : Dial) (x : D.X) :
    D.past t (D.base (D.change t q x)) = D.past t (D.base x) := by
  have eq : cut t (D.base (D.change t q x)) = cut t (D.base x) := by
    change cut t (modulate t q + D.base x) = _
    funext i
    by_cases hi : i < t
    · simp only [cut,ite_eq_left hi,Pi.add_apply,modulate,ite_eq_right hi.ne,zero_add]
    simp only [cut,ite_eq_right hi]
  rw [past,past,eq]

theorem change_base (t : ℕ) (q : Dial) (x : D.X) :
    D.base (D.change t q x) t = D.base x t + q := by
  change (modulate t q + D.base x) t = _
  rw [Pi.add_apply,modulate,ite_eq_left rfl,add_comm]

end Katznelson.Eleven.Device
end
