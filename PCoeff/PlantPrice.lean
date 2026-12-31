module

public import PCoeff.PlantSlot

/-! # The prefix tariff for a sparse replacement -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}

open Real Pressure PMix.Tree
open scoped Classical
namespace Plant
variable {α ι : Type} [Fintype ι] {G : Gauge α} {p ε : ℝ} {n : ℕ}

open Site Charts
variable (F : Free G p ι) (S : ℕ → Option (Bundle α))


def sites (j : ℕ) := slot F (S j)

def choices (ω : ℕ → ι) : Choices (sites F S) := fun j ↦ assign F (S j) (ω j)

theorem tariff (hp : G.a ≤ p) :
    Tariff (sites F S) G p (fun i ↦ debit G p (S i)) := by
  have hn := G.apos.trans hp
  refine ⟨hp,fun i ↦ ?_,fun i ↦ ?_⟩
  · cases S i with
    | none => exact le_rfl
    | some w =>
      exact mul_nonneg hn ((mul_nonneg (Nat.cast_nonneg _) G.zpos.le).trans (G.large _ _))
  · unfold sites
    cases S i with
    | none =>
      intro a
      change ι at a
      change F.P.free a ≤ exp 0 * G.wt p (F.word a)
      simpa only [exp_zero,one_mul] using
        (show F.P.free a ≤ G.wt p (F.word a) from F.price a)
    | some w =>
      intro a
      change 1 ≤ exp (p * G.roof _ w.word) * G.wt p w.word
      rw [Gauge.wt,← exp_add,neg_mul,add_neg_cancel,exp_zero]

end Plant


end Radial

end PMix.Fixed
