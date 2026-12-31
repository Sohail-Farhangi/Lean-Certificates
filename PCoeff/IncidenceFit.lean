module

public import PCoeff.IncidenceDomain

/-! # Fitting the target values inside a regular interval -/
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


theorem kernel_cont (P : Kernel k) : Continuous (fun z : Space k × Space k ↦ P z.1 z.2) :=
  (P.continuous.comp continuous_fst).clm_apply continuous_snd

theorem fit (ht : P x y / G x y = t) (hg : 0 < G x y)
    (hs : 0 < t) (hT : t < V) (ha : Triple (pencil P G H t 0) x) :
    ∃ M a b δ C, 0 < a ∧ b < V ∧ 0 < δ ∧ 0 < C ∧
    ∃ E ∈ 𝓝 x, ∃ F ∈ 𝓝 y, interiorBand P G E F a b δ C ∧
      ∀ X ⊆ E, domain P G H X a b M := by
  obtain ⟨M,W,hW,hh⟩ := ha.near
  obtain ⟨r,hr,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hh.and (eventually_mem_set.mpr (Ioo_mem_nhds hs hT)))
  rw [Real.closedBall_eq_Icc] at h
  have h₀ : t-r ≤ t+r := by linarith only [hr]
  have hg' := (kernel_cont G).tendsto (x,y)
  have hx := ((kernel_cont P).tendsto (x,y)).div hg' hg.ne'
  change Tendsto _ _ (𝓝 (P x y / G x y)) at hx
  rw [ht] at hx
  have hb := (hg'.eventually (eventually_gt_nhds hg)).and
    (hg'.eventually (eventually_lt_nhds (lt_add_one (G x y))))
  have hu := hx.eventually (eventually_mem_set.mpr (Ioo_mem_nhds
    (show t-r+r/2 < t by linarith) (show t < t+r-r/2 by linarith)))
  obtain ⟨E,hE,F,hF,hEF⟩ := mem_nhds_prod_iff.mp (hb.and hu)
  refine ⟨M,t-r,t+r,r/2,G x y+1,(h ⟨le_rfl,h₀⟩).2.1,(h ⟨h₀,le_rfl⟩).2.2,half_pos hr,
    by positivity,E ∩ W,inter_mem hE hW,F,hF,?_,?_⟩
  · intro v hv w hw
    have he := hEF (show (v,w) ∈ E ×ˢ F from ⟨hv.1,hw⟩)
    exact ⟨he.1.1,he.1.2.le,he.2.1.le,he.2.2.le⟩
  intro X hX s hs
  exact (h hs).1.mono fun _ he ↦ he X (hX.trans Set.inter_subset_right)

end Incidence

end PMix.Fixed
