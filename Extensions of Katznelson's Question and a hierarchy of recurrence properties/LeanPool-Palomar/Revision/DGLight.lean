module
public import Revision.DGAngle

/-! Weighted Cartesian charts on the quaternionic clock. -/
@[expose] public section
noncomputable section
namespace Katznelson.DualGraph
open Finset
open Set TopologicalSpace Filter Topology Function
open FiniteRotation Spin


abbrev Port := Bool × Label
variable {ρ : ℝ} (S : Scale ρ)

def light (u : ℂ) := max 0 (min 1 (4*‖u‖-1))

theorem light_pos {u : ℂ} (h : 0 < light u) : 1/4 < ‖u‖ := by
  have ht := lt_of_lt_of_le (lt_max_iff.mp h |>.resolve_left (lt_irrefl _)) (min_le_right _ _)
  linarith

theorem light_close {u v : ℂ} (h : |‖v‖ - ‖u‖| ≤ ρ/4) :
    |light v - light u| ≤ ρ := by
  have hρ := abs_nonneg _ |>.trans h
  apply (abs_max_sub_max_le_max _ _ _ _).trans
  rw [sub_self,abs_zero]
  refine max_le (by linarith) ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
  rw [sub_self,abs_zero]
  refine max_le (by linarith) ?_
  rw [abs_le] at h ⊢
  constructor <;> linarith

def weight (x : Spin) (b : Port) :=
  min (light (pixel x b.1)) (mask S.P (ang S.P (pixel x b.1)) b.2)

def tag (x : Spin) (b : Port) :=
  pick S.P (ang S.P (pixel x b.1)) b.2

theorem peaked (x : Spin) : Peaked (weight S x) := by
  refine ⟨fun b => ⟨le_min (le_max_left _ _) ((mask_peak _ _).1 _).1,
    (min_le_right _ _).trans ((mask_peak _ _).1 _).2⟩,?_⟩
  obtain ⟨a,ha⟩ := large_pixel x
  obtain ⟨b,hb⟩ := (mask_peak S.P (ang S.P (pixel x a))).2
  refine ⟨(a,b),?_⟩
  simp [weight,hb,light,show 1 ≤ 4*‖pixel x a‖-1 by linarith]

theorem light_test (hρ : 0 < ρ) :
    ∃ δ > (0:ℝ), ∀ x y : Spin, ∀ e : ℤ, |e| ≤ 1 →
      dist y (twist S.P e*x) < δ → ∀ b : Port,
        |weight S y b - weight S x b| ≤ ρ ∧
        (0 < weight S x b → 0 < weight S y b → tag S y b = tag S x b + e) := by
  obtain ⟨δ,hδ,hd⟩ := phase_test S
  refine ⟨min δ (ρ/4),by positivity,fun x y e he h b => ?_⟩
  have hp := (pixel_dist _ _ b.1).trans_lt h
  rw [pixel_rotate] at hp
  have hu := (abs_norm_sub_norm_le _ _).trans hp.le
  rw [norm_mul,ch_norm,one_mul] at hu
  have hl := light_close (hu.trans (min_le_right _ _))
  by_cases ht : 0 < light (pixel y b.1)
  · have hg := hd _ _ e (light_pos ht) (hp.trans_le (min_le_left _ _))
    exact ⟨(abs_min_sub_min_le_max _ _ _ _).trans (max_le hl (S.weight he hg b.2)),
      fun hx hy => S.adjust he hg (lt_min_iff.mp hx).2 (lt_min_iff.mp hy).2⟩
  have hz : weight S y b = 0 := le_antisymm
    ((min_le_left _ _).trans (not_lt.mp ht)) (((peaked S y).1 b).1)
  rw [hz,zero_sub,abs_neg,abs_of_nonneg (((peaked S x).1 b).1)]
  exact ⟨(min_le_left _ _).trans (by have := abs_le.mp hl; linarith),fun _ a => (lt_irrefl _ a).elim⟩

end Katznelson.DualGraph
end
