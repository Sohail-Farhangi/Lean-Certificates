module

public import IET.ChartDynamics
public import IET.LocalBlockArrow
public import IET.LocalSkew

/-! # A measurable full frame along almost every compact chart path -/

@[expose] public section
noncomputable section
namespace IET.Chart.Dynamics

open IET.Clock IET.Boundary IET.Prefix Filter MeasureTheory Set Mixing
open scoped Topology Classical

variable {T : ℝ → ℝ} {ι : Type} [Fintype ι] {σ : Measure Frequency}
  {m c : ℝ} {N k a t : ℕ}

local notation "Ω" => X T ι σ m c N

def periods (x : Ω) := roof (state x).r
def law (x : Ω) := ((state x).ν : Measure (Phase (ι → ℤ)))

instance (x : Ω) : IsProbabilityMeasure (law x) := by unfold law; infer_instance

theorem continuous_periods (v : ι → ℤ) : Continuous fun x : Ω => periods x v := by
  change Continuous fun x : Ω => ∑ i, (v i : ℝ) * (state x).r i
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_roof i)

theorem phase_next (x : Ω) :
    MeasurePreserving (Clock.pull (label x).D.toAddMonoidHom) (law x) (law (shift x)) :=
  ⟨pull_measurable _,(edge x).phase.symm⟩

theorem periods_next (x : Ω) (v : ι → ℤ) :
    periods x ((label x).D v) = (base x).a⁻¹ * periods (shift x) v := by
  have h := (arrow x).scaled (label x).D (edge x).coord (state x).r v
  rw [show (arrow x).roof (state x).r = _ from (edge x).roof] at h
  exact h

theorem witness [MeasurableSpace Circle] [BorelSpace Circle] [IsProbabilityMeasure σ]
    (hd : Rajchman σ) (x : Ω) : Nonempty (Witness (periods x) (law x)) :=
  (state x).law.witness (state x).minimal.pos hd

/-- One fixed lattice model E and a countable measurable choice of
rebasing integral automorphisms. -/
structure Mark (T : ℝ → ℝ) (ι : Type) [Fintype ι] (σ : Measure Frequency)
    (m c : ℝ) (N k a t : ℕ) where
  E : Gauge (ι → ℤ) k a t
  B : X T ι σ m c N → ((ι → ℤ) ≃+ (ι → ℤ))
  meas : ∀ D, MeasurableSet {x | B x = D}

namespace Mark

variable (M : Mark T ι σ m c N k a t)

def frame (x : Ω) := M.E.move (M.B x)
def transfer (x : Ω) := M.E.step (M.B x) (M.B (shift x)) (label x).D
def Good (x : Ω) := (M.frame x).Valid (law x) (periods x)
def gains (x : Ω) : ι → Lattice k := (M.frame x).q ∘ letter
def clock (x : Ω) := (M.frame x).period (periods x)
def widths (x : Ω) := (state x).L.w

theorem transfer_gain (x : Ω) (hx : M.Good x) (hy : M.Good (shift x)) (v : ι → ℤ) :
    (M.transfer x).full ((M.frame (shift x)).q v) = (M.frame x).q ((label x).D v) :=
  Gauge.step_full hx hy (phase_next x) (inv_pos.mpr (base x).pos) (periods_next x) v

theorem transfer_period (x : Ω) (hx : M.Good x) (hy : M.Good (shift x)) (v : Lattice t) :
    M.clock x ((M.transfer x).time v) = (base x).a⁻¹ * M.clock (shift x) v :=
  Gauge.step_period hx hy (phase_next x) (inv_pos.mpr (base x).pos) (periods_next x) v

theorem transfer_twist (x : Ω) (hx : M.Good x) (hy : M.Good (shift x)) :
    MeasurePreserving (M.transfer x).twistEquiv ((M.frame x).twistLaw (law x))
      ((M.frame (shift x)).twistLaw (law (shift x))) :=
  Gauge.step_twist hx hy (phase_next x) (inv_pos.mpr (base x).pos) (periods_next x)

theorem clock_gain (x : Ω) (hx : M.Good x) (i : ι) :
    M.clock x (M.E.π (M.gains x i)) = (state x).r i :=
  ((show (M.frame x).Valid _ _ from hx).period_time (letter i)).trans (roof_single _ _)

end Mark

variable [Fact (0 < c)]

theorem measurable_law : Measurable (law (T := T) (ι := ι) (σ := σ) (m := m)
    (c := c) (N := N)) := by
  have hp : Measurable (fun x : Ω => (state x).ν) := by
    apply measurable_laws
    intro v
    exact ((continuous_apply v).comp (transform_continuous.comp continuous_law)).measurable
  exact measurable_subtype_coe.comp hp

theorem mark_exists [MeasurableSpace Circle] [BorelSpace Circle] [IsProbabilityMeasure σ]
    (hd : Rajchman σ) {μ : Measure Ω} [IsProbabilityMeasure μ] (hμ : Ergodic shift μ) :
    ∃ (k a t : ℕ) (M : Mark T ι σ m c N k a t), ∀ᵐ x ∂μ, M.Good x := by
  have ht (x : Ω) (v : ι → ℤ) : periods (shift x) v = 0 ↔ periods x ((label x).D v) = 0 := by
    rw [periods_next, mul_eq_zero, or_iff_right (inv_pos.mpr (base x).pos).ne']
  obtain ⟨k,a,t,E,B,hB,h⟩ := gauge_family hμ periods law
    (fun v => (continuous_periods v).measurable) measurable_law
    (fun x => (label x).D) phase_next ht (witness hd)
  exact ⟨k,a,t,⟨E,B,hB⟩,h⟩

end IET.Chart.Dynamics
end
