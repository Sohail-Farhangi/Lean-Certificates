module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.Algebra.Order.Floor.Ring

/-!
# A closed subgroup of a real vector space is locally linear

Take the maximal vector subspace it contains and choose a complementary
subspace. If the intersection with the complement were nondiscrete,
a limiting direction on its unit sphere would generate another line
in the subgroup. Projection along the maximal subspace gives local
equality with that subspace.
-/

@[expose] public section
noncomputable section

namespace NilBohr.HKM.ClosedSubgroup

open Set Filter Function
open scoped Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def linearPart (P : AddSubgroup E) : Submodule ℝ E where
  carrier := {x | ∀ t : ℝ, t • x ∈ P}
  zero_mem' := fun _ => by rw [smul_zero]; exact P.zero_mem
  add_mem' := fun {x y} hx hy t => by rw [smul_add]; exact P.add_mem (hx t) (hy t)
  smul_mem' := fun r x hx t => by rw [smul_smul]; exact hx _

theorem linear_mem {P : AddSubgroup E} {x : E} (hx : x ∈ linearPart P) : x ∈ P := by
  simpa only [one_smul] using (hx (1 : ℝ))

theorem normalize {x : E} (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

theorem direction {P : AddSubgroup E} (hp : IsClosed (P : Set E)) {u : ℕ → E} (hu : ∀ n, u n ∈ P)
    (hz : Tendsto u atTop (𝓝 0)) {x : E}
    (hx : Tendsto (fun n => ‖u n‖⁻¹ • u n) atTop (𝓝 x)) : x ∈ linearPart P := by
  intro t
  let a (n : ℕ) := t * ‖u n‖⁻¹
  let z (n : ℕ) := ⌊a n⌋
  have hs : Tendsto (fun n => (a n - (z n : ℝ)) • u n) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun n => ‖u n‖) atTop (𝓝 0) by simpa using hz.norm) (fun n => norm_nonneg _)
    intro n
    have hle : 0 ≤ a n - z n := sub_nonneg.mpr (Int.floor_le _)
    have hlt : a n - z n ≤ 1 := by unfold z; linarith [Int.lt_floor_add_one (a n)]
    dsimp only
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hle]
    exact mul_le_of_le_one_left (norm_nonneg _) hlt
  have ht : Tendsto (fun n => z n • u n) atTop (𝓝 (t • x)) := by
    have hl := (hx.const_smul t).sub hs
    rw [sub_zero] at hl
    apply hl.congr
    intro n
    rw [← mul_smul,sub_smul,sub_sub_cancel]
    exact Int.cast_smul_eq_zsmul ℝ _ _
  exact hp.mem_of_tendsto ht (Eventually.of_forall fun n => P.zsmul_mem (hu n) _)

variable [FiniteDimensional ℝ E]

theorem discrete_slice {P : AddSubgroup E} (hp : IsClosed (P : Set E))
    {V : Submodule ℝ E} (hV : IsCompl (linearPart P) V) :
    ∀ᶠ x in 𝓝 (0 : E), x ∈ P → x ∈ V → x = 0 := by
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  by_contra h
  have hn : (0 : E) ∈ closure {x | x ∈ P ∧ x ∈ V ∧ x ≠ 0} := by
    rw [mem_closure_iff_frequently]
    exact fun hh => h (hh.mono fun x hx hp' hv => by
      by_contra hne
      exact hx ⟨hp',hv,hne⟩)
  obtain ⟨u,hu,hz⟩ := mem_closure_iff_seq_limit.mp hn
  let y (n : ℕ) := ‖u n‖⁻¹ • u n
  have hy (n : ℕ) : y n ∈ Metric.sphere (0 : E) 1 := by
    rw [Metric.mem_sphere,dist_zero_right]
    exact normalize (hu n).2.2
  obtain ⟨x,hx,φ,hφ,ht⟩ := (isCompact_sphere (0 : E) 1).tendsto_subseq hy
  have hl : x ∈ linearPart P := direction hp (fun n => (hu (φ n)).1)
    (hz.comp hφ.tendsto_atTop) ht
  have hv : x ∈ V := V.closed_of_finiteDimensional.mem_of_tendsto ht
    (Eventually.of_forall fun n => V.smul_mem _ (hu (φ n)).2.1)
  have he := (Submodule.disjoint_def.mp hV.disjoint) x hl hv
  subst x
  simp at hx

theorem local_linear {P : AddSubgroup E} (hp : IsClosed (P : Set E)) :
    ∀ᶠ x in 𝓝 (0 : E), x ∈ P → x ∈ linearPart P := by
  obtain ⟨V,hV⟩ := (linearPart P).exists_isCompl
  let f := (linearPart P).projection V hV
  have hc : Continuous (fun x => x - f x) :=
    continuous_id.sub f.continuous_of_finiteDimensional
  have ht : Tendsto (fun x => x - f x) (𝓝 0) (𝓝 0) := by simpa using hc.tendsto 0
  filter_upwards [ht.eventually (discrete_slice hp hV)] with x hx
  intro h
  have hf : f x ∈ linearPart P := (linearPart P).projection_apply_mem hV x
  have hv : x - f x ∈ V := by
    rw [← Submodule.projection_apply_eq_zero_iff hV,map_sub]
    exact sub_eq_zero.mpr (Submodule.projection_apply_of_mem_left hV hf).symm
  have he := sub_eq_zero.mp (hx (P.sub_mem h (linear_mem hf)) hv)
  rwa [he]

end NilBohr.HKM.ClosedSubgroup
