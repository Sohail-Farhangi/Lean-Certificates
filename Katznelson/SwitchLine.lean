module
public import Katznelson.SwitchLevel
public import Katznelson.SwitchAngle

/-! The one-channel interface. Phases are angles on the circle and enter the proof only via pure complex unit quaternions. -/
@[expose] public section
noncomputable section
namespace Katznelson.Switches
open Finset Palette Probes Spin FiniteRotation
open scoped Real ComplexConjugate

structure Lamp where
  status : ℝ
  phase : Torus
  high : Spin

abbrev Line (B : ℕ) := Fin B → Lamp
def scores {B : ℕ} (f : Line B) := fun b => (f b).status
def port {B : ℕ} (f : Line B) (b : Fin B) : Gate :=
  (angle (scores f) b,rot (f b).phase)

def output {B : ℕ} (f : Line B) (b : Fin B) :=
  if 0 < level (scores f) b then (f b).high else 1

variable {B : ℕ} {f g : Line B} {b : Fin B} {ε η : ℝ} {t m : ℕ}

structure Slide (t : ℕ) (ε η : ℝ) (f g : Line B) : Prop where
  score : ∀ i, |scores g i - scores f i| ≤ ε
  phase : ∀ i, dist (rot (g i).phase) (rot (f i).phase) ≤ η
  high : ∀ i, 1 < scores f i → 1 < scores g i →
    dist (g i).high (twist t 1 * (f i).high) ≤ η

structure Push (b : Fin B) (m : ℕ) (ε : ℝ) (f g : Line B) : Prop where
  score : ∀ i, |scores g i - scores f i| ≤ ε
  same : ∀ i, i ≠ b → scores g i = scores f i ∧ (g i).high = (f i).high
  early : ∀ i < b, (g i).phase = (f i).phase
  phase : dist (rot (g b).phase) (twist m 1 * rot (f b).phase) ≤ ε
  late : ∀ j, b < j → (scores f b < 3 ∨ scores g b < 3) →
    dist (rot (g j).phase) (rot (f j).phase) ≤ ε

theorem Push.start (h : Push b m ε f g) {i : Fin B} (hi : i ≤ b) :
    angle (scores g) i = angle (scores f) i :=
  angle_same fun j hj => (h.same j (hj.trans_le hi).ne).1

theorem Push.guard (h : Push b m ε f g)
    (hg : angle (scores f) b ≠ full) :
    ∃ i < b, 2 < scores f i ∧ 2 < scores g i := by
  by_contra! hn
  apply hg
  apply lit
  intro i hi
  by_contra! he
  exact he.not_ge (by rw [← (h.same _ hi.ne).1]; exact hn i hi he)

end Katznelson.Switches
end
