module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Tactic.Linarith

/-!
# A single weak limit on the limiting Gram space

The words indexing test vectors need not be independent; even their relations
may change with time. We bound the weak limit on the free vector space by
the limiting Gram seminorm before factoring and extending it. One ultrafilter
works simultaneously for all words, tests and tower depths.
-/

@[expose] public section

noncomputable section

namespace IET.Local

open Filter
open scoped InnerProductSpace Topology ComplexConjugate

variable {H E P G : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup P] [InnerProductSpace ℂ P]

def Weak (p : Filter ℕ) (x : ℕ → H) (v : H) : Prop :=
  ∀ y : H, Tendsto (fun n => ⟪y, x n⟫_ℂ) p (𝓝 ⟪y, v⟫_ℂ)

/-- Weak compactness of a ball, in the ultrafilter formulation used here. -/
theorem weak_limit [CompleteSpace H] (p : Ultrafilter ℕ) (x : ℕ → H)
    {C : ℝ} (hx : ∀ᶠ n in (p : Filter ℕ), ‖x n‖ ≤ C) :
    ∃ v, Weak (p : Filter ℕ) x v := by
  let g (n : ℕ) : WeakDual ℂ H := (InnerProductSpace.toDual ℂ H (x n)).toWeakDual
  have h := WeakDual.isCompact_closedBall (0 : StrongDual ℂ H) C
  obtain ⟨φ, _, hφ⟩ := h.ultrafilter_le_nhds' (p.map g) (by
    change ∀ᶠ n in (p : Filter ℕ), (g n).toStrongDual ∈ Metric.closedBall 0 C
    simpa [g, Metric.mem_closedBall] using hx)
  have ht : Tendsto g (p : Filter ℕ) (𝓝 φ) := hφ
  obtain ⟨v, hv⟩ := (InnerProductSpace.toDual ℂ H).surjective φ.toStrongDual
  refine ⟨v, fun y ↦ ?_⟩
  have h' := ((WeakDual.eval_continuous y).tendsto φ).comp ht
  change Tendsto (fun n => ⟪x n, y⟫_ℂ) _ (𝓝 (φ.toStrongDual y)) at h'
  rw [← hv, InnerProductSpace.toDual_apply_apply] at h'
  simpa only [Function.comp_def, inner_conj_symm] using (Complex.continuous_conj.tendsto _).comp h'

variable {p : Filter ℕ} {x : ℕ → H} {v : H}

/-- Weak lower semicontinuity with a convergent moving upper bound. -/
theorem Weak.bound [p.NeBot] {B : ℕ → ℝ} {b : ℝ} (hx : Weak p x v)
    (lim : Tendsto B p (𝓝 b)) (hB : ∀ᶠ n in p, ‖x n‖ ≤ B n) (hb : 0 ≤ b) :
    ‖v‖ ≤ b := by
  have h : ‖⟪v,v⟫_ℂ‖ ≤ ‖v‖ * b :=
    le_of_tendsto_of_tendsto (hx v).norm (tendsto_const_nhds.mul lim) <|
      hB.mono fun n hn => (norm_inner_le_norm v (x n)).trans <|
        mul_le_mul_of_nonneg_left hn (norm_nonneg _)
  simp [inner_self_eq_norm_sq_to_K] at h
  nlinarith

/-- Moving a test strongly against a bounded weakly convergent vector
preserves the limiting pairing. -/
theorem Weak.moving_test {C : ℝ} {u : ℕ → H} {t : H}
    (hx : Weak p x v) (hu : Tendsto u p (𝓝 t))
    (hB : ∀ᶠ n in p, ‖x n‖ ≤ C) :
    Tendsto (fun n => ⟪u n, x n⟫_ℂ) p (𝓝 ⟪t, v⟫_ℂ) := by
  have h0 : Tendsto (fun n => ⟪u n - t, x n⟫_ℂ) p (𝓝 0) := by
    apply squeeze_zero_norm' (hB.mono fun n hn =>
      (norm_inner_le_norm (u n - t) (x n)).trans <| mul_le_mul_of_nonneg_left hn (norm_nonneg _))
    simpa using ((hu.sub_const t).norm.mul_const C)
  simpa only [inner_sub_left, sub_add_cancel, zero_add] using h0.add (hx t)

open Finsupp in
/-- From Gram convergence to convergence of the norm of every polynomial. -/
theorem gram_norm {X : ℕ → G → E} {Z : G → P}
    (gram : ∀ a b, Tendsto (fun n => ⟪X n a, X n b⟫_ℂ) p (𝓝 ⟪Z a, Z b⟫_ℂ))
    (c : G →₀ ℂ) :
    Tendsto (fun n => ‖linearCombination ℂ (X n) c‖) p (𝓝 ‖linearCombination ℂ Z c‖) := by
  have h : Tendsto (fun n => ⟪linearCombination ℂ (X n) c, linearCombination ℂ (X n) c⟫_ℂ)
      p (𝓝 ⟪linearCombination ℂ Z c, linearCombination ℂ Z c⟫_ℂ) := by
    simp only [linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
      inner_smul_left, inner_smul_right]
    apply tendsto_finsetSum
    intro i _
    apply Tendsto.const_mul
    apply tendsto_finsetSum
    intro j _
    exact (gram j i).const_mul _
  simpa [inner_self_eq_norm_sq_to_K] using h.norm.sqrt

open Finsupp in
/-- A uniformly bounded sequence of local operators induces a single
bounded map on the limiting space. No independence of the generators
is assumed, even in the limit. -/
theorem weak_extension [CompleteSpace H] (u : Ultrafilter ℕ)
    (A : ℕ → E →L[ℂ] H) (X : ℕ → G → E) (Z : G → P)
    {C : ℝ} (hC : 0 ≤ C) (hA : ∀ᶠ n in (u : Filter ℕ), ‖A n‖ ≤ C)
    (gram : ∀ a b, Tendsto (fun n => ⟪X n a, X n b⟫_ℂ)
      (u : Filter ℕ) (𝓝 ⟪Z a, Z b⟫_ℂ))
    (hd : Dense (Submodule.span ℂ (Set.range Z) : Set P)) :
    ∃ T : P →L[ℂ] H, ‖T‖ ≤ C ∧ ∀ a, Weak u (fun n => A n (X n a)) (T (Z a)) := by
  have hw : ∀ a, ∃ v, Weak u (fun n => A n (X n a)) v := by
    intro a
    have hb : Tendsto (fun n => ‖X n a‖) (u : Filter ℕ) (𝓝 ‖Z a‖) := by
      simpa [inner_self_eq_norm_sq_to_K] using (gram a a).norm.sqrt
    apply weak_limit _ _ (C := C * (‖Z a‖ + 1))
    filter_upwards [hA, hb.eventually (gt_mem_nhds (lt_add_one _))] with n ha hn
    exact ((A n).le_of_opNorm_le ha _).trans (mul_le_mul_of_nonneg_left hn.le hC)
  choose w hw using hw
  have hn : ∀ c, ‖linearCombination ℂ w c‖ ≤ C * ‖linearCombination ℂ Z c‖ := by
    intro c
    have hc : Weak u (fun n => A n (linearCombination ℂ (X n) c))
        (linearCombination ℂ w c) := by
      intro y
      simp only [linearCombination_apply, Finsupp.sum, map_sum, map_smul, inner_sum, inner_smul_right]
      exact tendsto_finsetSum _ fun i _ => (hw i y).const_mul _
    exact hc.bound ((gram_norm gram c).const_mul C)
      (hA.mono fun n ha => (A n).le_of_opNorm_le ha _) (mul_nonneg hC (norm_nonneg _))
  have hd' : DenseRange (linearCombination ℂ Z) := by
    change Dense ((LinearMap.range (linearCombination ℂ Z)) : Set P)
    rwa [range_linearCombination]
  refine ⟨(linearCombination ℂ w).extendOfNorm (linearCombination ℂ Z),
    LinearMap.opNorm_extendOfNorm_le hd' hC hn, fun a => ?_⟩
  have he := LinearMap.extendOfNorm_eq hd' ⟨C, hn⟩ (Finsupp.single a 1)
  simp only [linearCombination_single, one_smul] at he
  rw [he]
  exact hw a

end IET.Local

end
