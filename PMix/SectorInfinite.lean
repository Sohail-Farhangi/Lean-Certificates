module

public import PMix.SectorGrid
public import PMix.SectorPeriods

/-! # One returning vector per letter forces infinite components -/
@[expose] public section
noncomputable section
namespace PMix.Sectors
open Filter Topology Set
variable {X Γ L : Type*} {g : Γ → X → X} {k d : ℕ} [Field L]

theorem Grid.infinite (B : Grid L g d) (hk : 2 < k) (x : X)
    (E : L × L →+ ℝ × ℝ) (v : Fin k → L × L)
    (hp : ∀ i, v i ∈ B.periods x)
    (hi : Function.Injective (fun c : Fin k → ℤ ↦ (E (∑ i, c i • v i)).2))
    (read : X → ℝ) {r : ℝ} (hr : 0 < r)
    (h : ∀ u, ‖E u‖ < r → read (B.shift u x) - read x = (E u).2) :
    (cluster (patches g d) x).Infinite := by
  obtain ⟨z,p,hz,ht⟩ := period_subsequence hk (fun i ↦ E (v i))
  let b (n : ℕ) := ∑ i, z n i • v i
  have hb (n : ℕ) : b n ∈ B.periods x :=
    (B.periods x).sum_mem fun i _ ↦ (B.periods x).zsmul_mem (hp i) _
  have he : Tendsto (fun n ↦ E (b n)) atTop (𝓝 p) := by
    simpa only [b,map_sum,map_zsmul] using ht
  let u (n : ℕ) := b (n+1) - b n
  have ht' : Tendsto (fun n ↦ E (u n)) atTop (𝓝 0) := by
    simpa only [u,map_sub,Function.comp_def,sub_self] using
      (he.comp (tendsto_add_atTop_nat 1)).sub he
  have hu (n : ℕ) : (E (u n)).2 ≠ 0 := by
    unfold u
    rw [map_sub,Prod.snd_sub,sub_ne_zero]
    exact fun hn ↦ Nat.succ_ne_self n (hz (hi hn))
  intro hf
  let S := (fun y ↦ read y - read x) '' cluster (patches g d) x
  have hc : IsClosed (S \ {0}) := ((hf.image _).sdiff (t := {0})).isClosed
  have ht'' : Tendsto (fun n ↦ (E (u n)).2) atTop (𝓝 0) := (continuous_snd.tendsto _).comp ht'
  have hw : (0 : ℝ) ∈ S \ {0} := by
    refine hc.mem_of_tendsto ht'' ?_
    have hu' : ∀ᶠ n in atTop, ‖E (u n)‖ < r :=
      (ht'.norm.eventually (gt_mem_nhds (by rwa [norm_zero])))
    filter_upwards [hu'] with n hn
    exact ⟨⟨_,(B.periods x).sub_mem (hb (n+1)) (hb n),h _ hn⟩,hu n⟩
  exact hw.2 rfl

end PMix.Sectors
