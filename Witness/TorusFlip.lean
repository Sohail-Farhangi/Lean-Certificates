module
public import Witness.Stripe
public import Witness.ContinuousFlip
public import Witness.Odometer
/-! Strong rigidity on the analytic witness. -/
@[expose] public section
noncomputable section
namespace Witness.Torus
open MeasureTheory Set Filter Metric
open scoped Topology

variable {T : ℕ → Tile} {e : ℕ → ℝ} {W : Words T e} {P : ℕ → ℕ} {a b : C1}
namespace Score
variable (D : Score W P a b)

variable {η : ℝ}
theorem flip (he : Budget e (η/100)) (hu : η < 1/2)
    (ha : ∀ j, Accurate (T j) (e j)) (hp : ∀ j, 0 < P j) :
    FlipLimit (rotor a b (D.skewFunction he.sum)) H (along T P) := by
  let Q := rotor a b (D.skewFunction he.sum)
  have hμ : Q.measure = area := rfl
  have hw : Q.measure.WeaklyRegular := by rw [hμ]; infer_instance
  have hh : MeasurePreserving H Q.measure Q.measure := H_preserves
  have h : StrongFlip Q.koopmanRep (pull hh H_twice) (along T P) := by
    refine strong_of_ae (T := Q) hh H_twice ?_
    have h1 : ∀ j, e j < 1 := fun j =>
      ((he.sum.le_tsum j (fun i _ => (he.positive i).le)).trans_lt he.total).trans (by linarith)
    have h2 := (D.E_good ha he h1).2
    have hm : MeasurePreserving Prod.fst Q.measure m := measurePreserving_fst (ν := m)
    filter_upwards [hm.quasiMeasurePreserving.ae h2] with p hx
    exact D.H_pointwise he.sum hp hx
  exact ⟨hh,H_twice,H_commutes _ _ _,h,h.doubles (pull_involutive _ _)⟩
end Score
end Witness.Torus
