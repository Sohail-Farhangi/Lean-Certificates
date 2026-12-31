module

public import PCoeff.IncidenceRays
public import PCoeff.IncidenceStep

/-! # Common ambient bounds and compact restrictions -/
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


theorem Cloud.enlarge (h : Cloud μ X D ε R) (hD : D ≤ C) (hR : R ≤ S) :
    Cloud μ X C ε S := by
  refine ⟨h.compact,h.support,h.bound.trans (closedBall_subset_closedBall hR),?_,h.mass⟩
  intro r hr ht x
  refine (h.grow r hr ht x).trans ?_
  gcongr

theorem jointly (hx : Rich k ε X) (hy : Rich k ε Y) (hε : 0 ≤ ε) (hs : 24*ε ≤ 1) :
    ∃ D R, Scale D ε R ∧
      ∃ μ ν : Measure (Space k), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      Cloud μ X D ε R ∧ Cloud ν Y D ε R := by
  obtain ⟨μ,hu,D,R,hD,hR,hm⟩ := hx.cloud
  obtain ⟨ν,hv,C,S,_,_,hn⟩ := hy.cloud
  exact ⟨max D C,max R S,⟨le_max_of_le_left hD,hε,hs,le_max_of_le_left hR⟩,
    μ,ν,hu,hv,hm.enlarge (le_max_left _ _) (le_max_left _ _),
    hn.enlarge (le_max_right _ _) (le_max_right _ _)⟩

theorem Cloud.restrict [IsFiniteMeasure μ] (h : Cloud μ X D ε R) (hc : IsClosed E) :
    Cloud (μ.restrict E) (X ∩ E) D ε R := by
  have hi := h.smaller (Measure.restrict_le_self (s := E))
  refine ⟨h.compact.inter_right hc,?_,Set.inter_subset_left.trans h.bound,hi.grow,hi.mass⟩
  exact (hi.support.and (ae_restrict_mem hc.measurableSet)).mono fun _ hx ↦ hx

end Incidence

end PMix.Fixed
