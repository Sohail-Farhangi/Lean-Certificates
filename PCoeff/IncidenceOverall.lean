module

public import PCoeff.IncidencePencil
public import PCoeff.IncidencePositive

/-! # A lower bound averaged over the pencil parameter -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Incidence
open Metric Radial
open scoped Classical
variable {k : ℕ} {x y z v w : Space k} {f g : Space k →L[ℝ] ℝ}
  {a b c d r s t u C D K L M R S U V ε : ℝ}
  {μ ν : Measure (Space k)} {E F X Y : Set (Space k)}

variable {B : Kernel k}

variable {i j m n : ℕ}

variable {P G H : Kernel k} {δ : ℝ}


def interiorBand (P G : Kernel k) (X Y : Set (Space k)) (a b δ C : ℝ) :=
  ∀ x ∈ X, ∀ y ∈ Y, 0 < G x y ∧ G x y ≤ C ∧
    a+δ ≤ P x y/G x y ∧ P x y/G x y ≤ b-δ

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem joint_int (P G H : Kernel k) (a b : ℝ) (hr : 0 < r) :
    Integrable (fun w : ℝ × Space k × Space k ↦ sample (pencil P G H w.1 0) r w.2)
      ((volume.restrict (Icc a b)).prod (μ.prod ν)) := by
  have : IsFiniteMeasure (volume.restrict (Icc a b)) := ⟨by simp⟩
  have he : Continuous (fun w : ℝ × Space k × Space k ↦ pencil P G H w.1 0) :=
    (pencil_cont P G H).comp (continuous_fst.prodMk continuous_const)
  have hh : Continuous (fun w : ℝ × Space k × Space k ↦ sample (pencil P G H w.1 0) r w.2) :=
    (continuous_tent r).comp ((he.clm_apply continuous_snd.fst).clm_apply continuous_snd.snd)
  apply Integrable.of_bound hh.aestronglyMeasurable (1/r)
  filter_upwards with w
  rw [Real.norm_eq_abs,sample,abs_of_nonneg (tent_nn _ _)]
  exact tent_bound hr _

omit [IsFiniteMeasure μ] in
theorem Cloud.product (hx : Cloud μ X D ε R) (hy : Cloud ν Y D ε R) :
    ∀ᵐ z ∂μ.prod ν, z ∈ X ×ˢ Y := by
  refine (Measure.ae_prod_iff_ae_ae
    (hx.compact.measurableSet.prod hy.compact.measurableSet)).mpr ?_
  exact hx.support.mono fun x hx ↦ hy.support.mono fun y hy ↦ ⟨hx,hy⟩

theorem overall (H : Kernel k) (hx : Cloud μ X D ε R) (hy : Cloud ν Y D ε R)
    (hC : 0 < C) (hr : 0 < r) (he : r/(2*C) ≤ δ)
    (hp : interiorBand P G X Y a b δ C) :
    (μ.prod ν).real univ * (1/(2*C)) ≤
      ∫ t in Icc a b, mass μ ν (pencil P G H t 0) r := by
  have hi := joint_int (μ := μ) (ν := ν) P G H a b hr
  unfold mass
  rw [integral_integral_swap (f := fun t z ↦ sample (pencil P G H t 0) r z) hi,
    ← smul_eq_mul,← integral_const]
  refine integral_mono_ae (integrable_const _) hi.integral_prod_right ?_
  filter_upwards [hx.product hy] with z hz
  obtain ⟨hs,hb,h₁,h₂⟩ := hp _ hz.1 _ hz.2
  simp only [sample,pencil_eval,zero_mul,sub_zero]
  exact tent_lower hr hC hs hb (by linarith only [he,h₁]) (by linarith only [he,h₂])

end Incidence

end PMix.Fixed
