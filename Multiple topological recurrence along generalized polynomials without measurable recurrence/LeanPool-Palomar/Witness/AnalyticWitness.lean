module
public import Witness.AnalyticRotor
public import Witness.Distality
/-! The analytic witness, on the selected odometer periods. -/
@[expose] public section
noncomputable section
namespace Witness.Torus
open MeasureTheory Set Filter Metric
open scoped Topology

/-- The upper distal-rank bound is exhibited by the actual circle
skew product over a rotation (rotor); the lower bound is the explicit
failure of discrete spectrum. The given map to the rotation by
(a, 2b) is the whole Kronecker factor. -/
def AnalyticWitness (S : Set ℕ) (η : ℝ) : Prop :=
  ∃ (a b : C1) (g : C(C1,ℝ)) (θ : C1 → C1), Measurable θ ∧
    (∀ x, AnalyticAt ℝ (fun t => g (wrap t)) x) ∧
    let T := rotor a b g
    T.measure = area ∧
    (∀ p, T.act step p = (p.1+a,p.2+b+wrap (g p.1))) ∧
    AnalyticDiffeomorphism T ∧ Distal T ∧ AllOrbits T ∧ UniqueLaw T ∧
    Kronecker T (rotation area (a,(2:ℕ) • b)) (quotient θ) ∧ ¬ DiscreteSpectrum T ∧
    FlipLimit T H S ∧ ∃ K : Set Square, IsCompact K ∧ Avoids T S η K



variable {T : ℕ → Tile} {e : ℕ → ℝ} {W : Words T e} {P : ℕ → ℕ} {a b : C1}
namespace Score
variable (D : Score W P a b)

set_option maxHeartbeats 800000 in
include D in
theorem analytic_witness {η : ℝ} (he : Budget e (η/100)) (hη : 0 < η) (hu : η < 1/2)
    (ha : ∀ j, Accurate (T j) (e j)) (hp : ∀ j, 0 < P j)
    {L : ℕ → ℕ} (h : HitsBoxes L a b) (hr : Recurring (along T P)) :
    AnalyticWitness (along T P) η := by
  let g := D.skewFunction he.sum
  have hu' (i) : e i < 1 :=
    ((he.sum.le_tsum i (fun j _ => (he.positive j).le)).trans_lt he.total).trans (by linarith)
  have hf := D.flip he hu ha hp
  have ht := D.theta_step he ha hu'
  obtain ⟨hk,hn⟩ := full_factor (a := a) (b := b) (g := g) D.theta_meas ht hf hr
  have hv := unique_skew (g := g) (θ := D.theta) h D.theta_meas ht hk
  exact ⟨a,b,g,D.theta,D.theta_meas,D.analytic he.sum,rfl,rotor_step _ _ _,
    analytic_diffeo a b (g := g) (D.analytic he.sum),distal a b g,rotor_minimal (g := g) hv,hv,hk,hn,hf,
    D.avoids he hη hu ha hp⟩
end Score
end Witness.Torus
