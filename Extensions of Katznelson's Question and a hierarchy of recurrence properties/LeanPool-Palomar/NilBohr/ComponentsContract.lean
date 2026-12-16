module

public import NilBohr.ComponentsDerivative
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Quantitative local inversion of squaring

The inverse derivative is half the identity. A first-order approximation
with error 1/4 gives a contracting neighborhood. Uniform contraction
on this ball gives convergence of iterates on the corresponding open
subset of the group.
-/

@[expose] public section
noncomputable section

namespace NilBohr.NilSystems.Components

open Filter Set Function
open scoped Topology NNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem contract_near {s : E → E} {a : E} (hs : s a = a)
    (hd : HasStrictFDerivAt s ((twice E).symm : E →L[ℝ] E) a) :
    ∀ᶠ x in 𝓝 a, dist (s x) a ≤ (3/4 : ℝ) * dist x a := by
  obtain ⟨U,hu,he⟩ := hd.approximates_deriv_on_nhds
    (c := (1/4 : ℝ≥0)) (Or.inr (by norm_num))
  filter_upwards [hu] with x hx
  have h := he x hx a (mem_of_mem_nhds hu)
  rw [hs] at h
  change ‖s x - a - (twice E).symm (x - a)‖ ≤ _ at h
  rw [half_apply] at h
  norm_num at h
  have h'' := norm_add_le (s x - a - (2 : ℝ)⁻¹ • (x-a)) ((2 : ℝ)⁻¹ • (x-a))
  rw [sub_add_cancel,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)] at h''
  rw [dist_eq_norm,dist_eq_norm]
  linarith

variable {G : Type} [Group G] [TopologicalSpace G]

omit [NormedSpace ℝ E] in
/-- Geometric contraction of the chart distance implies the uniform
shrinking property in the original group. -/
theorem shrink_chart (e : OpenPartialHomeomorph G E) (he : (1 : G) ∈ e.source)
    (U : Set G) (hu : U ⊆ e.source) (r : ℝ) (hb : ∀ x ∈ U, dist (e x) (e 1) < r)
    (s : G → G) (hm : MapsTo s U U)
    (hd : ∀ x ∈ U, dist (e (s x)) (e 1) ≤ (3/4 : ℝ) * dist (e x) (e 1)) :
    ∀ V ∈ 𝓝 (1 : G), ∀ᶠ n : ℕ in atTop, MapsTo (s^[n]) U V := by
  have he' (n : ℕ) (x : G) (hx : x ∈ U) :
      dist (e (s^[n] x)) (e 1) ≤ (3/4 : ℝ)^n * r := by
    induction n with
    | zero => simpa using (hb x hx).le
    | succ n ih =>
      rw [iterate_succ_apply',pow_succ',mul_assoc]
      exact (hd _ (hm.iterate n hx)).trans (mul_le_mul_of_nonneg_left ih (by norm_num))
  intro V hv
  have hv' : e.symm ⁻¹' V ∈ 𝓝 (e 1) := e.tendsto_symm he hv
  obtain ⟨ε,hε,hs⟩ := Metric.mem_nhds_iff.mp hv'
  have ht : Tendsto (fun n : ℕ => (3/4 : ℝ)^n * r) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (3/4 : ℝ)) (by norm_num)).mul_const r
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn
  intro x hx
  have hc := hs (Metric.mem_ball.mpr (lt_of_le_of_lt (he' n x hx) hn))
  rwa [mem_preimage,e.left_inv (hu (hm.iterate n hx))] at hc

/-- Extract arbitrarily small invariant neighborhoods on which the
square-root branch contracts. -/
theorem root_chart [CompleteSpace E] [IsTopologicalGroup G]
    (e : OpenPartialHomeomorph G E) (he : (1 : G) ∈ e.source)
    (hd : HasStrictFDerivAt (fun y => e (e.symm y * e.symm y))
      (twice E : E →L[ℝ] E) (e 1)) (V : Set G) (hv : V ∈ 𝓝 (1 : G)) :
    ∃ R : LocalRoots G, R.U ⊆ V := by
  let a := e 1
  let f := fun y => e (e.symm y * e.symm y)
  have hf : f a = a := by simp only [f,a,e.left_inv he,mul_one]
  let A := hd.toOpenPartialHomeomorph f
  have ha : a ∈ A.source := hd.mem_toOpenPartialHomeomorph_source
  have ha' : a ∈ A.target := hf ▸ A.map_source ha
  have haa : A.symm a = a := by
    exact (congrArg A.symm hf.symm).trans (A.left_inv ha)
  have hi : HasStrictFDerivAt A.symm ((twice E).symm : E →L[ℝ] E) a := by
    have hh : HasStrictFDerivAt A.symm ((twice E).symm : E →L[ℝ] E) (f a) := hd.to_localInverse
    rwa [hf] at hh
  have hc : ∀ᶠ y in 𝓝 a, e.symm y * e.symm y ∈ e.source := by
    have ht : Tendsto (fun y => e.symm y * e.symm y) (𝓝 a) (𝓝 (1 : G)) := by
      simpa only [one_mul] using (e.tendsto_symm he).mul (e.tendsto_symm he)
    exact ht (e.open_source.mem_nhds he)
  have hev : ∀ᶠ y in 𝓝 a, y ∈ A.source ∧ y ∈ A.target ∧ y ∈ e.target ∧
      e.symm y * e.symm y ∈ e.source ∧ e.symm y ∈ V ∧
      dist (A.symm y) a ≤ 3/4 * dist y a := by
    filter_upwards [A.open_source.mem_nhds ha,A.open_target.mem_nhds ha',
      e.open_target.mem_nhds (e.map_source he),hc,e.tendsto_symm he hv,
      contract_near haa hi] with y hy hz he' hc' hv' hd'
    exact ⟨hy,hz,he',hc',hv',hd'⟩
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hev
  let B := Metric.ball a r
  let U := e.source ∩ e ⁻¹' B
  let s := fun x => e.symm (A.symm (e x))
  have hm : MapsTo A.symm B B := by
    intro y hy
    apply Metric.mem_ball.mpr
    have hh : dist y a < r := Metric.mem_ball.mp hy
    exact lt_of_le_of_lt (hs hy).2.2.2.2.2 (by linarith)
  have hu (x : G) (hx : x ∈ U) : e x ∈ B := hx.2
  have ht (x : G) (hx : x ∈ U) : A.symm (e x) ∈ e.target := (hs (hm (hu x hx))).2.2.1
  have hse (x : G) (hx : x ∈ U) : e (s x) = A.symm (e x) := e.right_inv (ht x hx)
  have hsu : MapsTo s U U := by
    intro x hx
    exact ⟨e.map_target (ht x hx),show e (s x) ∈ B by rw [hse x hx]; exact hm hx.2⟩
  have hsd (x : G) (hx : x ∈ U) :
      dist (e (s x)) (e 1) ≤ 3/4 * dist (e x) (e 1) := by
    rw [hse x hx]
    exact (hs (hu x hx)).2.2.2.2.2
  refine ⟨{
    U := U
    s := s
    ho := e.isOpen_inter_preimage Metric.isOpen_ball
    h1 := ⟨he,Metric.mem_ball_self hr⟩
    cont := ?_
    maps := hsu
    sq := ?_
    inj := ?_
    shrink := shrink_chart e he U inter_subset_left r (fun x hx => Metric.mem_ball.mp (hu x hx))
      s hsu hsd
  },?_⟩
  · exact e.continuousOn_symm.comp
      (A.continuousOn_symm.comp (e.continuousOn.mono inter_subset_left)
        (fun x hx => (hs (hu x hx)).2.1)) (fun x hx => ht x hx)
  · intro x hx
    apply e.injOn ((hs (hm (hu x hx))).2.2.2.1) hx.1
    exact A.right_inv (hs (hu x hx)).2.1
  · intro x hx y hy heq
    apply e.injOn hx.1 hy.1
    apply A.injOn (hs (hu x hx)).1 (hs (hu y hy)).1
    change e (e.symm (e x) * e.symm (e x)) = e (e.symm (e y) * e.symm (e y))
    rw [e.left_inv hx.1,e.left_inv hy.1]
    exact congrArg e heq
  · intro x hx
    have hvx : e.symm (e x) ∈ V := (hs (hu x hx)).2.2.2.2.1
    rwa [e.left_inv hx.1] at hvx

end NilBohr.NilSystems.Components
