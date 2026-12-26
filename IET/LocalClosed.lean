module

public import IET.LocalApproxLimit

/-!
# Compatibility of a conditional phase law is a closed condition

A diagonal approximation suffices. At stage n we approximate the
geometry and the first n Fourier coefficients simultaneously.
-/

@[expose] public section
noncomputable section

namespace IET.Chart

open Filter MeasureTheory Set IET.Boundary Mixing
open scoped Topology

variable {T : ℝ → ℝ} {ι : Type} [Fintype ι] {L : Layout ι} {r : ι → ℝ}
  {K : ℕ → Layout ι} {R : ℕ → ι → ℝ}
  {σ : Measure Frequency} {ν : ProbabilityMeasure (Phase (ι → ℤ))}
  {ρ : ℕ → ProbabilityMeasure (Phase (ι → ℤ))}

/-- Finitely many moments and an arbitrarily tight geometric tolerance
can be attained by one actual induction. -/
theorem HasLaw.finite_approx (h : HasLaw T L r σ ν) {δ : ℝ} (hδ : 0 < δ)
    {κ : Type} [Fintype κ] (v : κ → ι → ℤ) :
    ∃ (ε : ℝ) (A : Approx T L r ε), ε < δ ∧
      ∀ i, dist (spectralFourier σ (.ofAdd (A.clock (v i)))) (Clock.transform ν (v i)) < δ := by
  obtain ⟨e,V,_,he,hm⟩ := h
  obtain ⟨n,hn,hf⟩ := ((he.eventually (gt_mem_nhds hδ)).and
    (eventually_all.mpr fun i => Metric.tendsto_nhds.mp (hm (v i)) δ hδ)).exists
  exact ⟨e n,V n,hn,hf⟩

theorem Matches.approx_law (h : Matches K R L r id)
    (hs : ∀ n, HasLaw T (K n) (R n) σ (ρ n)) (ht : Tendsto ρ atTop (𝓝 ν))
    {ε : ℝ} (he : 0 < ε) {κ : Type} [Fintype κ] (v : κ → ι → ℤ) :
    ∃ A : Approx T L r ε,
      ∀ i, dist (spectralFourier σ (.ofAdd (A.clock (v i)))) (Clock.transform ν (v i)) < ε := by
  have hρ (i : κ) : Tendsto (fun n => Clock.transform (ρ n) (v i)) atTop
      (𝓝 (Clock.transform ν (v i))) :=
    ((continuous_apply _).comp Clock.transform_continuous).continuousAt.tendsto.comp ht
  have hδ : 0 < ε/4 := by positivity
  obtain ⟨n, hn, hv⟩ := ((h.eventually_slack he).and
    (eventually_all.mpr fun i => Metric.tendsto_nhds.mp (hρ i) _ hδ)).exists
  obtain ⟨δ,A,hd,ha⟩ := (hs n).finite_approx hδ v
  refine ⟨hn.change hd he A, fun i => ?_⟩
  change dist (spectralFourier σ (.ofAdd (A.clock (v i)))) (Clock.transform ν (v i)) < ε
  exact (dist_triangle _ (Clock.transform (ρ n) (v i)) _).trans_lt
    ((add_lt_add (ha i) (hv i)).trans (by linarith))

theorem Matches.closed_law (h : Matches K R L r id)
    (hs : ∀ n, HasLaw T (K n) (R n) σ (ρ n)) (ht : Tendsto ρ atTop (𝓝 ν)) :
    HasLaw T L r σ ν := by
  let e (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hp (n : ℕ) : 0 < e n := by unfold e; positivity
  obtain ⟨v,hv⟩ := exists_surjective_nat (ι → ℤ)
  choose V hV using fun n => h.approx_law hs ht (hp n) (fun j : Fin (n+1) => v j.val)
  refine ⟨e,V,hp,he,?_⟩
  intro a
  obtain ⟨j, rfl⟩ := hv a
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  filter_upwards [eventually_ge_atTop j, he.eventually (gt_mem_nhds hδ)] with n hn hc
  exact (hV n ⟨j,by omega⟩).trans hc

end IET.Chart

end
