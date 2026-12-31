module

public import PMix.SeenRecord

/-! # One compact set for all joint observations -/
@[expose] public section
noncomputable section
namespace PMix.Reversal.Atlas
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.L.m} {δ : ℝ} {D : Settings U.family.A}

open MeasureTheory PMix.Zip
open PMix.Slicing
open PMix.Components PMix.Variation PMix.Observation ProbabilityTheory
open scoped ProbabilityTheory

variable {X : Type*} [MeasurableSpace X] (A : U.Admitted ω D δ)

namespace Admitted
variable {u : U.states ω} {b : ℕ → ℕ} {p : Plane} {t : ℝ}



variable {k : ℕ → ℕ} {J : ProbabilityMeasure Graph}


def enclosure (δ : ℝ) : Set Picture :=
  (boxPlane δ ×ˢ boxPlane δ) ×ˢ (Icc 0 1 ×ˢ Icc 0 1)

theorem enclosure_compact : IsCompact (enclosure δ) :=
  (compact_plane.prod compact_plane).prod (isCompact_Icc.prod isCompact_Icc)

include A in
theorem record_bounded (j k : ℕ) :
    ∀ᵐ p ∂(recordLaw U ω j k : Measure Picture), p ∈ enclosure δ := by
  rw [← (A.record_mp j k).map_eq]
  refine (ae_map_iff (A.record_mp j k).measurable.aemeasurable enclosure_compact.measurableSet).mpr ?_
  have h (p : Plane) (hp : p ∈ squareUnit) :
      (U.stage ω j).scan p ∈ boxPlane δ :=
    A.bounded_domain _ ((U.stage ω j).scan_valid (U.family.normalized ω) (A.scale_pos _) hp)
  filter_upwards [square_full,(toss_mp (U.family.normalized ω) k).quasiMeasurePreserving.ae
    square_full] with p hp hk
  exact ⟨⟨h _ hp,h _ hk⟩,Ico_subset_Icc_self hp.1,Ico_subset_Icc_self hk.1⟩

def framesAt (U : Atlas n) (ω : ℕ → Fin U.L.m) :=
  closure (range (fun r : ℕ × ℕ ↦ recordLaw U ω r.1 r.2))

include A in
theorem frames_compact : IsCompact (framesAt U ω) := by
  apply isCompact_closure_of_isTightMeasureSet
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε hε
  refine ⟨enclosure δ,enclosure_compact,?_⟩
  rintro m ⟨ρ,⟨⟨j,k⟩,rfl⟩,rfl⟩
  exact le_trans (le_of_eq (A.record_bounded j k)) hε.le

end Admitted
end PMix.Reversal.Atlas
