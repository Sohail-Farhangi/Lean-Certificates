module

public import PCoeff.IncidenceSpread

/-! # Near-full-dimensional ambient probabilities on the two ray sets -/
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


theorem Rich.spread (h : Rich (k-1) ε X) (hk : 0 < k)
    (hf : ∀ x ∈ X, f x = 1) : Rich k ε (rays X) := by
  obtain ⟨hc,μ,hu,hs,C,hC,hμ⟩ := h
  have ht : ∀ᵐ x ∂μ, f x = 1 := hs.mono fun _ hx ↦ hf _ hx
  refine ⟨rays_compact hc,Incidence.spread μ,inferInstance,spread_support hc hs,
    2*‖f‖*C,by positivity,fun y r hr hR ↦ ?_⟩
  refine (spread_ball ht hr (by positivity) (fun x ↦ hμ x r hr hR) y).trans_eq ?_
  have hp : r^k = r^(k-1)*r := by rw [← pow_succ,Nat.sub_add_cancel hk]
  conv_rhs => rw [hp]
  ring

theorem Rich.cloud (h : Rich k ε X) :
    ∃ μ : Measure (Space k), IsProbabilityMeasure μ ∧
      ∃ D R, 0 ≤ D ∧ 0 ≤ R ∧ Cloud μ X D ε R := by
  obtain ⟨hc,μ,hu,hs,hm⟩ := h
  obtain ⟨C,hC,hg⟩ := hm.growth
  obtain ⟨R,hR⟩ := hc.isBounded.subset_closedBall 0
  exact ⟨μ,hu,C,max 0 R,hC,le_max_left _ _,
    hc,hs,hR.trans (closedBall_subset_closedBall (le_max_right _ _)),hg,by simp⟩

end Incidence

end PMix.Fixed
