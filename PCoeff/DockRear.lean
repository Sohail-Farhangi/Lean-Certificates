module

public import PCoeff.DockVacant
public import PCoeff.DockRadial

/-! # Full-measure past coverage on the unnormalized inlet -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Dock
open PMix.Rauzy Return PMix.Marker Suspend Radial Matrix
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {A J l v t b : List (Arrow (Fin k))} {x y z : Space k}
  {g : Gaps r A J} {F G : Set (Space k × Space k)}


def blank (r : Rows (Fin k)) (A J : List (Arrow (Fin k))) :=
  inlet r A \ ⋃ w : Block r A J 1, rear w

theorem rear_null (C : Return.Cut r A J) (hs : Standard r) (hc : Clean (A++J)) :
    volume (Sector.cut (total r) (blank r A J) 1) = 0 := by
  refine inlet_null C hs sdiff_subset
    ((inlet_patch C hs).meas.diff (MeasurableSet.iUnion (rear_meas C hs))) ?_
  apply measure_mono_null _ (ae_iff.mp (law_rear C hs hc 1))
  exact fun _ h hh ↦ h.2.2 (mem_iUnion.mpr hh)

theorem rear_full (C : Return.Cut r A J) (hs : Standard r) (hc : Clean (A++J)) :
    ∀ᵐ z ∂volume, ∀ (_ : 0 < total r z), unitVec r z ∈ inlet r A →
      ∃ w : Block r A J 1, unitVec r z ∈ rear w := by
  filter_upwards [multiples (rear_null C hs hc)] with z hz
  intro h₀ hi
  obtain ⟨n,hn⟩ := exists_nat_gt (total r z)
  have ht : 0 < (n:ℝ)+1 := by positivity
  by_contra h
  apply hz n
  refine ⟨?_,?_⟩
  · change unitVec r (((n:ℝ)+1)⁻¹ • z) ∈ blank r A J
    rw [unit_scale _ (inv_pos.mpr ht).ne']
    exact ⟨hi,fun hh ↦ h (mem_iUnion.mp hh)⟩
  rw [map_smul,smul_eq_mul,mem_Ioc,inv_mul_le_iff₀ ht,mul_one]
  exact ⟨mul_pos (inv_pos.mpr ht) h₀,by linarith⟩

end Dock
end PMix.Fixed
