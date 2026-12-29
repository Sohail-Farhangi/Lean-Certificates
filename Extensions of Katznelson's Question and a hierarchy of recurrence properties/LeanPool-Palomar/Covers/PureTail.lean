module
public import Covers.ZeroRisk
public import Covers.Calm

/-! From the vanishing relative variances to an eventual point mass. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven.Tempo
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Gears Routing Loom Stages Spin Charts

variable {S : Set Profile} {D : Device S} (B : Tempo D)
open scoped ENNReal

open Belief Belief.Law
variable {B} {μ : ProbabilityMeasure D.X}

def settled (x : D.X) (p : S) := ∀ᶠ i in atTop, profile i x = Law.point p

theorem back_point {x : D.X} {p : S} {n : ℕ} (hx : x ∈ calm D n) (hp : settled x p) :
    profile n x = Law.point p := by
  obtain ⟨j,hj,hj'⟩ := (hp.and (eventually_ge_atTop n)).exists
  refine Watch.backwards (P:=fun i => profile i x = Law.point p) hj ?_ hj'
  intro i hi _ h
  rw [update_profile hi hx,h,biased_point]

theorem pure_calm (hs : IsClosed S) (h : B.flow.InvariantLaw μ) (n : ℕ) :
    ∀ᵐ x ∂limited μ n, ∃ p : S, settled x p := by
  have hh : ∀ᵐ x ∂limited μ n, ∀ t ≥ n, ∃ p : S, profile t x = Law.point p := by
    refine ae_all_iff.mpr fun t => ae_all_iff.mpr fun ht => ?_
    exact (ae_all_iff.mpr (fun k => risk_ae h ht k)).mono fun _ hu => Law.pure hs hu
  filter_upwards [hh,ae_restrict_mem (μ:=(μ:Measure D.X)) (calm_closed n).measurableSet] with x hx he
  obtain ⟨p,hp⟩ := hx n le_rfl
  refine ⟨p,?_⟩
  filter_upwards [eventually_ge_atTop n] with i hi
  induction i,hi using Nat.le_induction with
  | base => exact hp
  | succ i hi ih =>
    obtain ⟨q,hq⟩ := hx (i+1) (by omega)
    rw [update_profile hi he,hq,biased_point] at ih
    exact hq.trans ih

theorem settled_ae (hs : IsClosed S) (h : B.flow.InvariantLaw μ) :
    ∀ᵐ x ∂(μ:Measure D.X), ∃ p : S, settled x p := by
  apply ae_iff.mpr
  refine nonpos_iff_eq_zero.mp (le_of_tendsto_of_tendsto tendsto_const_nhds err_lim ?_)
  filter_upwards with n
  refine le_trans ?_ (calm_mass h n)
  have he := (ae_restrict_iff' (calm_closed n).measurableSet).mp (pure_calm hs h n)
  exact measure_mono_ae (he.mono fun x hx hh => fun hu => hh (hx hu))

end Katznelson.Eleven.Tempo
end
