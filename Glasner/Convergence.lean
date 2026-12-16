module
public import Glasner.Limit
public import Glasner.Aut

/-! Uniform coordinate control implies compact-open convergence, including the inverses.
Compactness of the domain rules out escaping counterexamples. -/
@[expose] public section
noncomputable section
namespace Katznelson.Glasner
open Spin Tower FiniteRotation Set Filter Topology

namespace Ladder
variable (C : Ladder)

theorem map_limit {u : ℕ → C(C.omegaSpace,C.omegaSpace)}
    {v : C(C.omegaSpace,C.omegaSpace)} (h : ∀ (n : ℕ) (x : C.omegaSpace) (q : ℤ),
      dist ((v x).val q) ((u n x).val q) ≤ 2*C.r n) :
    Tendsto u atTop (𝓝 v) := by
  apply ContinuousMap.tendsto_nhds_compactOpen.mpr
  intro K hK U hU hv
  by_contra hn
  have hb : ∀ i : ℕ, ∃ n ≥ i, ∃ x ∈ K, u n x ∉ U := by
    intro i
    obtain ⟨n,hi,he⟩ := frequently_atTop.mp (not_eventually.mp hn) i
    unfold MapsTo at he
    push Not at he
    exact ⟨n,hi,he⟩
  choose n hn x hx hbad using hb
  obtain ⟨y,hy,φ,hφ,hlim⟩ := hK.tendsto_subseq hx
  have ha : Tendsto (n ∘ φ) atTop atTop :=
    (tendsto_atTop_mono hn tendsto_id).comp hφ.tendsto_atTop
  have hu : Tendsto (fun j => u (n (φ j)) (x (φ j))) atTop (𝓝 (v y)) := by
    apply tendsto_subtype_rng.mpr
    apply tendsto_pi_nhds.mpr
    intro q
    have hq : Continuous (fun p : C.omegaSpace => (v p).val q) :=
      (continuous_apply q).comp v.continuous.subtype_val
    apply (hq.continuousAt.tendsto.comp hlim).congr_dist
    have hsmall : Tendsto (fun i => 2 * C.r (n (φ i))) atTop (𝓝 0) := by
      simpa only [mul_zero,Function.comp_def] using (C.small.comp ha).const_mul 2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsmall
      (fun _ => dist_nonneg) (fun i => h _ _ q)
  obtain ⟨j,hj⟩ := (hu.eventually (hU.mem_nhds (hv hy))).exists
  exact hbad (φ j) hj

theorem converge {u : ℕ → ℤ} (hu : ∀ n, u n ∈ (C.E n).S) :
    Tendsto (fun n => C.system.homeo (u n)) atTop (𝓝 (C.system.homeo 1)) := by
  apply graph_emb.toIsInducing.tendsto_nhds_iff.mpr
  apply Tendsto.prodMk_nhds
  · apply C.map_limit
    intro n x q
    rw [dist_comm]
    exact C.near (hu n) x q
  apply C.map_limit
  intro n x q
  change dist (x.val (-1+q)) (x.val (-u n+q)) ≤ _
  have h := C.near (hu n) x (q-u n-1)
  rw [show u n + (q-u n-1) = -1+q by omega,
      show 1 + (q-u n-1) = -u n+q by omega] at h
  exact h

end Ladder

end Katznelson.Glasner
end
