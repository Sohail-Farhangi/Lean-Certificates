module

public import NilBohr.ComponentsTrap
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Triangular contraction

A uniformly contracting map on Q remains uniformly contracting after
adding a vector coordinate v ↦ (v − d(q))/2 with continuous forcing
vanishing at the identity. Compact trapping neighborhoods in Q give
arbitrarily small open invariant rectangles.
-/

@[expose] public section
noncomputable section

namespace NilBohr.NilSystems.Components.LocalRoots

open Set Filter Function
open scoped Topology

variable {Q E : Type} [Group Q] [TopologicalSpace Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

def step (R : LocalRoots Q) (d : Q → E) (x : Q × E) :=
  (R.s x.1, (2 : ℝ)⁻¹ • (x.2 - d x.1))

theorem step_bound (R : LocalRoots Q) (d : Q → E) (x : Q × E) :
    ‖(R.step d x).2‖ ≤ (‖x.2‖ + ‖d x.1‖) / 2 := by
  change ‖(2 : ℝ)⁻¹ • (x.2 - d x.1)‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
  linarith [norm_sub_le x.2 (d x.1)]

theorem step_fst (R : LocalRoots Q) (d : Q → E) (n : ℕ) (x : Q × E) :
    ((R.step d)^[n] x).1 = R.s^[n] x.1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply',iterate_succ_apply' R.s]
    exact congrArg R.s ih

theorem step_shrink (R : LocalRoots Q) (d : Q → E) (hd : Tendsto d (𝓝 1) (𝓝 0))
    (U : Set (Q × E)) (hu : ∀ x ∈ U, x.1 ∈ R.U) (r : ℝ) (hr : ∀ x ∈ U, ‖x.2‖ < r)
    (hm : MapsTo (R.step d) U U) :
    ∀ V ∈ 𝓝 ((1 : Q),(0 : E)), ∀ᶠ n : ℕ in atTop, MapsTo ((R.step d)^[n]) U V := by
  intro V hv
  obtain ⟨A,ha,B,hb,hsub⟩ := mem_nhds_prod_iff.mp hv
  obtain ⟨ε,he,hε⟩ := Metric.mem_nhds_iff.mp hb
  have hs := R.shrink _ (hd (Metric.ball_mem_nhds 0 (half_pos he)))
  obtain ⟨N,hN⟩ := eventually_atTop.mp hs
  have heq (m : ℕ) (x : Q × E) (hx : x ∈ U) :
      ‖((R.step d)^[N+m] x).2‖ ≤ (1/2 : ℝ)^m * r + ε/2 := by
    induction m with
    | zero =>
      rw [pow_zero,one_mul]
      exact (hr _ (hm.iterate _ hx)).le.trans (le_add_of_nonneg_right (by positivity))
    | succ m ih =>
      have hd' : ‖d ((R.step d)^[N+m] x).1‖ ≤ ε/2 := by
        rw [step_fst]
        simpa [Metric.mem_ball] using (Metric.mem_ball.mp
          (show d (R.s^[N+m] x.1) ∈ Metric.ball 0 (ε/2) from hN _ (by omega) (hu x hx))).le
      rw [Nat.add_succ,iterate_succ_apply',pow_succ]
      exact (R.step_bound d _).trans (by linarith)
  have ht : Tendsto (fun n : ℕ => (1/2 : ℝ)^n * r) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num)).mul_const r
  obtain ⟨M,hM⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds (half_pos he)))
  filter_upwards [R.shrink _ ha,eventually_ge_atTop (N+M)] with n hn hl
  intro x hx
  apply hsub
  constructor
  · rw [step_fst]
    exact hn (hu x hx)
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show N ≤ n by omega)
    apply hε
    rw [Metric.mem_ball,dist_zero_right]
    have hi : (1/2 : ℝ)^m * r < ε/2 := hM m (by omega)
    exact (heq m x hx).trans_lt (by linarith)

theorem step_trap [T2Space Q] [LocallyCompactSpace Q] (R : LocalRoots Q)
    (d : Q → E) (hd : Tendsto d (𝓝 1) (𝓝 0))
    (V : Set (Q × E)) (hv : V ∈ 𝓝 ((1 : Q),(0 : E))) :
    ∃ U : Set (Q × E), IsOpen U ∧ (1,0) ∈ U ∧ U ⊆ V ∧ MapsTo (R.step d) U U ∧
      ∀ W ∈ 𝓝 ((1 : Q),(0 : E)), ∀ᶠ n : ℕ in atTop, MapsTo ((R.step d)^[n]) U W := by
  obtain ⟨A,ha,B,hb,hsub⟩ := mem_nhds_prod_iff.mp hv
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp hb
  obtain ⟨K,hk,_,hk',ha',hs⟩ := R.trap _ (inter_mem ha (hd (Metric.ball_mem_nhds _ hr)))
  let U := interior K ×ˢ Metric.ball (0 : E) r
  have hm : MapsTo (R.step d) U U := by
    intro x hx
    refine ⟨hs (interior_subset hx.1),?_⟩
    have hl : ‖x.2‖ < r := by simpa [Metric.mem_ball] using hx.2
    have ht : d x.1 ∈ Metric.ball 0 r := (ha' (interior_subset hx.1)).2
    rw [Metric.mem_ball,dist_zero_right] at ht ⊢
    exact (R.step_bound d x).trans_lt (by linarith)
  exact ⟨U,isOpen_interior.prod Metric.isOpen_ball,⟨mem_interior_iff_mem_nhds.mpr hk,
    Metric.mem_ball_self hr⟩,fun x hx => hsub ⟨(ha' (interior_subset hx.1)).1,hr' hx.2⟩,
    hm,R.step_shrink d hd U (fun x hx => hk' (interior_subset hx.1)) r
      (fun _ hx => by simpa [Metric.mem_ball] using hx.2) hm⟩

end NilBohr.NilSystems.Components.LocalRoots
