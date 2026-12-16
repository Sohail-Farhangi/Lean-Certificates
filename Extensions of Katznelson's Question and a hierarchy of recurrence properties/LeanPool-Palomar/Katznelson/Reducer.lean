module
public import Katznelson.Euclidean

/-! The uniform finite-dimensional reduction used for both random
table values and the assembly of local formulas. -/
@[expose] public section
noncomputable section
namespace Katznelson
open Spin

structure Reducer (ι : Type) [Fintype ι] (m : ℕ) (ε : ℝ) where
  s : ℕ
  order : 2 ≤ s
  tol : ℝ
  pos : 0 < tol
  g : (ι → ℂ) → Spin
  ok : ∀ (b : ℤ) (x y : ι → ℂ), x ≠ 0 → y ≠ 0 →
    (∀ i, ‖y i - ch b (root s) * x i‖ ≤ tol * ‖x‖) →
    dist (g y) (twist m b * g x) < ε

theorem reducer_multiple (ι : Type) [Fintype ι] [Nonempty ι] {m : ℕ} (hm : 2 ≤ m)
    {ε : ℝ} (hε : 0 < ε) : ∃ b : Reducer ι m ε, m ∣ b.s := by
  classical
  obtain ⟨s,hs,hdiv,f,hf,he⟩ := finite_sphere ι hm
  have hc : UniformContinuous (f ∘ euclid) :=
    CompactSpace.uniformContinuous_of_continuous (hf.comp euclid_cont)
  obtain ⟨ρ,hρ,hco⟩ := Metric.uniformContinuous_iff.mp hc ε hε
  let g (x : ι → ℂ) := if h : x ≠ 0 then f (euclid (radial x h)) else 1
  refine ⟨⟨s,hs,ρ/4,by positivity,g,fun b x y hx hy hb => ?_⟩,hdiv⟩
  have hp : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have ht : ‖y - ch b (root s) • x‖ ≤ ρ/4 * ‖x‖ :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr hb
  have hr := radial_dist _ _ (spun_ne s b hx) hy
  rw [norm_smul,ch_norm,one_mul] at hr
  have hdist : dist (radial y hy) (radial _ (spun_ne s b hx)) < ρ := by
    apply lt_of_mul_lt_mul_left _ hp.le
    nlinarith
  have heq := hco hdist
  simp only [Function.comp_apply] at heq
  rw [euclid_radial s b x hx,he] at heq
  simpa only [g,dite_eq_left hx,dite_eq_left hy] using heq

theorem reducer (ι : Type) [Fintype ι] [Nonempty ι] {m : ℕ} (hm : 2 ≤ m)
    {ε : ℝ} (hε : 0 < ε) : Nonempty (Reducer ι m ε) := by
  obtain ⟨b,_⟩ := reducer_multiple ι hm hε
  exact ⟨b⟩

end Katznelson
end
