module
public import Szemeredi.Systems
public import Szemeredi.Orbit
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped BoundedContinuousFunction

namespace Szemeredi.Walk
variable {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]

/-- Translations of observables on the discrete group. -/
def left (a : G) : (G →ᵇ ℝ) →ₗ[ℝ] (G →ᵇ ℝ) where
  toFun f := f.compContinuous ⟨fun x => a * x, continuous_of_discreteTopology⟩
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

theorem left_apply (a : G) (f : G →ᵇ ℝ) (x : G) : left a f x = f (a * x) := rfl

private def cob (F : Finset G) : (G →ᵇ ℝ) →ₗ[ℝ] (G →ᵇ ℝ) :=
  (F.card : ℝ) • LinearMap.id - ∑ h ∈ F, left h

private lemma cob_apply (F : Finset G) (f : G →ᵇ ℝ) (x : G) :
    cob F f x = F.card * f x - ∑ h ∈ F, f (h * x) := by
  simp [cob, LinearMap.sum_apply, left_apply]

private def cone (F : Finset G) : PointedCone ℝ (G →ᵇ ℝ) where
  carrier := {v | ∃ f, ∀ x, cob F f x ≤ v x}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro u v ⟨f, hf⟩ ⟨g, hg⟩
    refine ⟨f + g, fun x => ?_⟩
    rw [map_add]
    exact add_le_add (hf x) (hg x)
  smul_mem' := by
    rintro ⟨r, hr⟩ u ⟨f, hf⟩
    refine ⟨r • f, fun x => ?_⟩
    rw [map_smul]
    exact mul_le_mul_of_nonneg_left (hf x) hr

private def constantSub (G : Type*) [Group G] [TopologicalSpace G] :
    Submodule ℝ (G →ᵇ ℝ) where
  carrier := {f | ∀ x, f x = f 1}
  zero_mem' := fun _ => rfl
  add_mem' := by
    intro x y hx hy g
    exact congrArg₂ (· + ·) (hx g) (hy g)
  smul_mem' := by
    intro c x hx g
    exact congrArg (fun t : ℝ => c * t) (hx g)

structure Stationary (F : Finset G) where
  M : (G →ᵇ ℝ) →ₗ[ℝ] ℝ
  normed : M 1 = 1
  mono : ∀ f g, (∀ x, f x ≤ g x) → M f ≤ M g
  step : ∀ f, ∑ h ∈ F, M (left h f) = F.card * M f

/-- The constants carry a positive linear functional even after adjoining
the coboundaries of the finite random walk to the positive cone. -/
theorem stationary_exists (F : Finset G) (hF : F.Nonempty) : Nonempty (Stationary F) := by
  let e := (BoundedContinuousFunction.evalCLM ℝ (1 : G) (β := ℝ)).toLinearMap.toPMap
    (constantSub G)
  have hn : (0 : ℝ) < F.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hF)
  have hpos : ∀ v : e.domain, (v : G →ᵇ ℝ) ∈ cone F → 0 ≤ e v := by
    rintro v ⟨f, hf⟩
    have hv : ∀ x, v.val x = v.val 1 := v.property
    change 0 ≤ v.val 1
    let b := sSup (range f)
    have hbd : BddAbove (range f) := by
      refine ⟨‖f‖, ?_⟩
      rintro _ ⟨x, rfl⟩
      exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x)
    have hb : b ≤ b + v.val 1 / F.card := by
      apply csSup_le (range_nonempty _)
      rintro _ ⟨x, rfl⟩
      have hsum := Finset.sum_le_card_nsmul F (fun h => f (h * x)) b
        (fun h _ => le_csSup hbd (mem_range_self (h * x)))
      rw [nsmul_eq_mul] at hsum
      have h₁ := hf x
      rw [cob_apply, hv] at h₁
      rw [← sub_le_iff_le_add', le_div_iff₀ hn]
      linarith
    have hn' : 0 ≤ v.val 1 / F.card := by linarith only [hb]
    have h₀ := (le_div_iff₀ hn).mp hn'
    simpa only [zero_mul] using h₀
  have hd : ∀ y : G →ᵇ ℝ, ∃ v : e.domain, (v : G →ᵇ ℝ) + y ∈ cone F := by
    intro y
    refine ⟨⟨BoundedContinuousFunction.const G ‖y‖, fun _ => rfl⟩, 0, fun x => ?_⟩
    rw [map_zero]
    change 0 ≤ ‖y‖ + y x
    have h : |y x| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using y.norm_coe_le_norm x
    linarith [(abs_le.mp h).1]
  obtain ⟨M, he, hM⟩ := riesz_extension (cone F) e hpos hd
  refine ⟨M, he ⟨1, fun _ => rfl⟩, ?_, ?_⟩
  · intro f g h
    have hmem : g - f ∈ cone F := by
      refine ⟨0, fun x => ?_⟩
      rw [map_zero]
      exact sub_nonneg.mpr (h x)
    exact sub_nonneg.mp ((map_sub M g f) ▸ hM _ hmem)
  · intro f
    have h₀ : M (cob F f) = 0 := by
      have h₁ := hM (cob F f) ⟨f, fun x => le_rfl⟩
      have h₂ := hM (cob F (-f)) ⟨-f, fun x => le_rfl⟩
      rw [map_neg, map_neg] at h₂
      exact le_antisymm (neg_nonneg.mp h₂) h₁
    simp only [cob, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      LinearMap.sum_apply, map_sub, map_smul, smul_eq_mul, map_sum] at h₀
    exact (sub_eq_zero.mp h₀).symm

end Szemeredi.Walk
