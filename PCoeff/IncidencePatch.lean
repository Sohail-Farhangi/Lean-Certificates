module

public import PCoeff.IncidenceFit

/-! # A compact positive patch around a pair of support points -/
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


theorem patch [IsFiniteMeasure μ] (h : Cloud μ X D ε R) (hx : x ∈ μ.support)
    (hE : E ∈ 𝓝 x) : ∃ X' ⊆ X ∩ E, ∃ μ' : Measure (Space k),
      IsFiniteMeasure μ' ∧ 0 < μ' univ ∧ Cloud μ' X' D ε R := by
  obtain ⟨r,hr,he⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hE
  refine ⟨X ∩ closedBall x r,Set.inter_subset_inter (Set.Subset.refl X) he,μ.restrict (closedBall x r),
    inferInstance,?_,h.restrict isClosed_closedBall⟩
  rw [Measure.restrict_apply_univ]
  exact (Measure.mem_support_iff_forall _).mp hx _ (closedBall_mem_nhds _ hr)

theorem positive_product [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hx : 0 < μ univ) (hy : 0 < ν univ) : 0 < (μ.prod ν).real univ := by
  refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
  rw [← univ_prod_univ,Measure.prod_prod]
  exact mul_ne_zero hx.ne' hy.ne'

def Charged (μ ν : Measure (Space k)) (X : Set (Space k)) (B : Kernel k)
    (M L : ℝ) (n : ℕ) :=
  Active B X M ∧ ∀ m ≥ n, L < mass μ ν B (width m)

end Incidence

end PMix.Fixed
