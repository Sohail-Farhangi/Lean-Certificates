module
public import Katznelson.LimitFlip

/-! Compactness yields a finite-window test for each continuous
observable. Works directly on the ambient product, without choosing
a metric on the odometer or replacing observables by cylinders. -/
@[expose] public section
noncomputable section
namespace Katznelson.Tower
open FiniteRotation Spin
namespace Chain
variable (C : Chain)

open Filter Topology

structure Match (j : ℕ) (p q : C.Names) : Prop where
  counter : ∀ i ≤ j, p.1 i = q.1 i
  names : ∀ a ≤ j, ∀ t : ℤ, |(t:ℝ)| ≤ (C.A j).T →
    dist (p.2 a t) (q.2 a t) ≤ 3*C.err j

theorem window {F : C.Names → ℝ} (hc : Continuous F) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, ∀ j ≥ k, ∀ p q : C.Names, C.Match j p q → |F p - F q| ≤ ε := by
  by_contra! he
  choose k hk p q hm hb using he
  obtain ⟨⟨u,v⟩,φ,hφ,h⟩ := CompactSpace.tendsto_subseq (fun n => (p n,q n))
  have hp : Tendsto (p ∘ φ) atTop (𝓝 u) := (continuous_fst.tendsto (u,v)).comp h
  have hq : Tendsto (q ∘ φ) atTop (𝓝 v) := (continuous_snd.tendsto (u,v)).comp h
  have ht : Tendsto (k ∘ φ) atTop atTop :=
    (tendsto_atTop_mono hk tendsto_id).comp hφ.tendsto_atTop
  have hh : u = v := by
    apply Prod.ext
    · funext i
      refine tendsto_nhds_unique_of_eventuallyEq (((continuous_apply i).comp continuous_fst).tendsto u |>.comp hp)
        (((continuous_apply i).comp continuous_fst).tendsto v |>.comp hq) ?_
      filter_upwards [ht.eventually (eventually_ge_atTop i)] with n hn
      exact (hm (φ n)).counter i hn
    funext a t
    have hf : Continuous (fun r : C.Names => r.2 a t) :=
      (continuous_apply _).comp ((continuous_apply _).comp continuous_snd)
    have hd := ((hf.tendsto u).comp hp).dist ((hf.tendsto v).comp hq)
    have hg := (C.small.comp ht).const_mul (3:ℝ)
    rw [mul_zero] at hg
    refine dist_le_zero.mp (le_of_tendsto_of_tendsto hd hg ?_)
    filter_upwards [ht.eventually (eventually_ge_atTop a),
      ht.eventually (eventually_ge_atTop t.natAbs)] with n hn hn'
    apply (hm (φ n)).names a hn
    have hh' := hn'.trans (C.grows.id_le (k (φ n)))
    simpa using (Nat.cast_le.mpr hh' : (t.natAbs:ℝ) ≤ (C.A (k (φ n))).T)
  subst v
  have hl := ge_of_tendsto (((hc.tendsto u |>.comp hp).sub
    (hc.tendsto u |>.comp hq)).abs) (Eventually.of_forall fun n => (hb (φ n)).le)
  exact (not_le.mpr hε) (by simpa using hl)

end Chain

end Katznelson.Tower
end
