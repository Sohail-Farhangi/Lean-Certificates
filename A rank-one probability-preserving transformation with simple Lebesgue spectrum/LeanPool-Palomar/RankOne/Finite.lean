/-
Portions adapted from OpenAI, openai/math, lean/OAI/Analysis/Littlewood,
revision 0364b3e06d1c3b91010358658966a9ae79491f15, Apache-2.0.
Adapted to carry integer labels through the approximation and sampling.
-/
module

public import RankOne.Sample
public import RankOne.Spread

/-!
# The finite theorem

First choose the number M of available offsets. For every sufficiently
large number N of columns, sample and round a model. The result has
no tower height parameter. Later we can leave room for the next value
of M when choosing the current value of N.
-/

@[expose] public section

noncomputable section

set_option maxHeartbeats 1600000

namespace RankOne

open Filter Complex OAI.AsymptoticallyMinimalLittlewood
open scoped Topology

lemma unitCircle_parameter {z : ℂ} (hz : ‖z‖=1) :
    ∃ t∈Set.Icc (0:ℝ) 1, z=realPhase (2*Real.pi*t) := by
  let Z : Circle := ⟨z,by change dist z 0=1; simpa using hz⟩
  let u := (AddCircle.homeomorphCircle (T := (1:ℝ)) one_ne_zero).symm Z
  let t := AddCircle.equivIco (1:ℝ) 0 u
  refine ⟨t.val,⟨t.property.1,by simpa using t.property.2.le⟩,?_⟩
  have hu : (t.val : UnitAddCircle)=u := AddCircle.coe_equivIco
  have hs : Circle.exp (2*Real.pi*t.val)=Z := by
    rw [show 2*Real.pi*t.val=2*Real.pi/(1:ℝ)*t.val by ring]
    rw [← AddCircle.toCircle_apply_mk,hu,← AddCircle.homeomorphCircle_apply one_ne_zero]
    exact (AddCircle.homeomorphCircle one_ne_zero).apply_symm_apply Z
  have hcoe := congrArg (fun w : Circle ↦ (w : ℂ)) hs
  simpa only [Circle.coe_exp,realPhase,mul_comm] using hcoe.symm

lemma pow_realPhase (t : ℝ) (k : ℕ) :
    realPhase (2*Real.pi*t) ^ k = realPhase (2*Real.pi*t*k) := by
  rw [realPhase,← Complex.exp_nat_mul,realPhase]
  congr 1
  push_cast
  ring

lemma budget_sqrt {δ : ℝ} (hδ : 0 < δ) (hδ20 : δ < 1/20) :
    Real.sqrt ((1+δ)^3/(1-δ)) ≤ 1+10*δ := by
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by linarith,?_⟩
  rw [div_le_iff₀ (by linarith : 0 < 1-δ)]
  nlinarith [mul_pos (sq_pos_of_pos hδ) (show 0 < 77-101*δ by linarith)]

theorem finite (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℕ, 0 < M ∧ ∀ᶠ N : ℕ in atTop, Nonempty (Good ε M N) := by
  let δ := min (ε/300) (1/100)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ20 : δ < 1/20 := (min_le_right _ _).trans_lt (by norm_num)
  have hu : 300*δ ≤ ε := by linarith [show δ ≤ ε/300 from min_le_left _ _]
  obtain ⟨M,p,D,hM,hp,hpd,hmp,he,he'⟩ :=
    input_exists (show 0 < δ/3 by positivity) (by linarith)
  obtain ⟨P⟩ := spread D hM hδ hδ20 (by linarith) he'
  obtain ⟨X,L,C,hC,hL,hX,hE,hmax⟩ := label_sampler P hδ hδ20
  have hc : Tendsto (fun N : ℕ ↦ C/(N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine ⟨M,hM,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ),hc.eventually (gt_mem_nhds hδ),
    hE.eventually (lt_mem_nhds (show 1-8*δ < L by linarith))] with N hN hc' heN
  change C/(N:ℝ) < δ at hc'
  change 1-8*δ < (∑ k : Fin N, energy M (X N k))/(N:ℝ) at heN
  have hN' : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N from hN)
  choose b hb hround using fun k ↦ (hX N hN k).round hM hδ20 hp (by linarith) (by linarith)
  refine ⟨⟨b,hb,X N,(fun k ↦ 20*(1+5*δ-energy M (X N k))),?_,hround,?_⟩⟩
  · intro z w hz hw
    obtain ⟨t,ht,rfl⟩ := unitCircle_parameter hw
    simp_rw [sc,pow_realPhase]
    exact (hmax N hN z hz t ht).trans (by linarith [budget_sqrt hδ hδ20])
  · rw [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have hmul := (lt_div_iff₀ hN').mp heN
    linarith [mul_le_mul_of_nonneg_left (show 260*δ ≤ ε by linarith) hN'.le]

end RankOne
