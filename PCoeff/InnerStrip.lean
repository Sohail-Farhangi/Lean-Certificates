module

public import PCoeff.GridVol

/-! # An inner strip against an arbitrary open linear half-space -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}

namespace Upper
open Real Metric
open scoped Classical
variable {H C r b t : ℝ} {s : Set (Space d)} {ι : Type*} [Fintype ι]

variable {f : Space d →ₗ[ℝ] ℝ} {x y : Space d}


def strip (f : Space d →ₗ[ℝ] ℝ) (b : ℝ) :=
  {x | ‖x‖ ≤ 1 ∧ 0 < f x ∧ ∃ y, ‖y‖ ≤ b ∧ f x ≤ f y}

def slide (f : Space d →ₗ[ℝ] ℝ) (b : ℝ) (y : Space d) (i : Fin (levels b)) :=
  (fun z ↦ z + (i.val:ℝ) • y) ⁻¹' strip f b

def maximal (f : Space d →ₗ[ℝ] ℝ) (b : ℝ) (y : Space d) :=
  ‖y‖ ≤ b ∧ ∀ z, ‖z‖ ≤ b → f z ≤ f y

theorem maximal_exists (f : Space d →ₗ[ℝ] ℝ) (hb : 0 < b) :
    ∃ y, maximal f b y := by
  obtain ⟨y,hy,he⟩ := (isCompact_closedBall (0:Space d) b).exists_isMaxOn
    ⟨0,mem_closedBall_self hb.le⟩ f.continuous_of_finiteDimensional.continuousOn
  rw [mem_closedBall,dist_zero_right] at hy
  exact ⟨y,hy,fun z hz ↦ he (show z ∈ closedBall (0:Space d) b by
    rwa [mem_closedBall,dist_zero_right])⟩

theorem strip_meas (f : Space d →ₗ[ℝ] ℝ) (hb : 0 < b) :
    MeasurableSet (strip f b) := by
  obtain ⟨y,hy⟩ := maximal_exists f hb
  have he : strip f b = {x | ‖x‖ ≤ 1} ∩ f ⁻¹' Ioc 0 (f y) := by
    ext x
    exact ⟨fun ⟨h,hx,u,hu,hf⟩ ↦ ⟨h,hx,hf.trans (hy.2 u hu)⟩,
      fun ⟨h,hx,hf⟩ ↦ ⟨h,hx,y,hy.1,hf⟩⟩
  rw [he]
  exact (measurableSet_le (by fun_prop) measurable_const).inter
    (measurableSet_Ioc.preimage f.continuous_of_finiteDimensional.measurable)

theorem slide_disjoint (hy : maximal f b y) :
    Pairwise (Function.onFun Disjoint (slide f b y)) := by
  intro i j he
  apply Set.disjoint_left.mpr
  intro z hi hj
  have key : ∀ i j : Fin (levels b), z ∈ slide f b y i → z ∈ slide f b y j →
      i.val < j.val → False := by
    rintro i j ⟨_,hi,_⟩ ⟨_,_,u,hu,hf⟩ hij
    have hd := hf.trans (hy.2 u hu)
    simp only [map_add,map_smul,smul_eq_mul] at hi hd
    have hn : 0 ≤ f y := by simpa using hy.2 0 (by simpa using (norm_nonneg y).trans hy.1)
    have ht : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast hij
    linarith only [hi,hd,mul_le_mul_of_nonneg_right ht hn]
  rcases lt_or_gt_of_ne he with h|h
  · exact key i j hi hj h
  exact key j i hj hi h

end Upper

end Radial

end PMix.Fixed
