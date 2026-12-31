module

public import PMix.ChartFlow
public import PMix.TrailTimes

/-! # The actual integer time specified by a limiting word -/
@[expose] public section
noncomputable section
namespace PMix.Reversal.Atlas
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.L.m} {δ : ℝ} {D : Settings U.family.A}

open MeasureTheory PMix.Zip
open PMix.Slicing
open PMix.Components PMix.Variation PMix.Observation ProbabilityTheory
open scoped ProbabilityTheory

variable {X : Type*} [MeasurableSpace X] (A : U.Admitted ω D δ)

namespace Admitted
variable {u : U.states ω} {b : ℕ → ℕ} {p : Plane} {t : ℝ}



variable (l : List (Fin (n+2)))

def instant (j : ℕ) : ℕ := (l.map (A.chain.clock j)).sum

theorem instant_ticks (j : ℕ) :
    (U.scaleAt ω j)⁻¹ * (A.instant l j : ℝ) = ticks (U.rAt ω j) l := by
  induction l with
  | nil => simp [ticks,instant]
  | cons i l ih =>
    change _ * ((A.chain.clock j i + A.instant l j : ℕ) : ℝ) =
      U.rAt ω j i + ticks (U.rAt ω j) l
    rw [Nat.cast_add,mul_add,ih,A.chain.clock_eq]
    rfl

theorem instant_top (h : l ≠ []) : Tendsto (A.instant l) atTop atTop := by
  cases l with
  | nil => contradiction
  | cons i l =>
    exact tendsto_atTop_mono (f := fun j ↦ A.chain.clock j i)
      (fun j ↦ Nat.le_add_right _ (A.instant l j)) (A.chain.clock_top (fun _ ↦ i))

theorem ticks_limit (hb : Tendsto (U.cell ω ∘ b) atTop (𝓝 u.val)) :
    Tendsto (fun j ↦ ticks (U.rAt ω (b j)) l) atTop (𝓝 (ticks u.val.1.2 l)) := by
  have hr : Tendsto (U.rAt ω ∘ b) atTop (𝓝 u.val.1.2) := hb.fst_nhds.snd_nhds
  induction l with
  | nil => exact tendsto_const_nhds
  | cons i l ih => exact (tendsto_pi_nhds.mp hr i).add ih

end Admitted
end PMix.Reversal.Atlas
