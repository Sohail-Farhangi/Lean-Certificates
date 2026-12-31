module

public import PMix.SeenPair

/-! # The limiting marginal of an observed tower level -/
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



def sheet (A : U.Admitted ω D δ) (u : U.states ω) : ProbabilityMeasure Plane :=
  ProbabilityMeasure.map (⟨(A.Frame u).area,A.probability u⟩ : ProbabilityMeasure (A.Frame u).Points) (A.Frame u).read

theorem sheet_eq (u : U.states ω) : (A.sheet u : Measure Plane) =
    volume.restrict (domain u.val.1.1 u.val.1.2) := (read_area (A.Frame u)).map_eq

theorem panel_mass (hb : Tendsto (U.cell ω ∘ b) atTop (𝓝 u.val))
    {E : Set Plane} (he : MeasurableSet E) :
    Tendsto (fun j ↦ (panel U ω (b j) : Measure Plane).real E)
      atTop (𝓝 ((A.sheet u : Measure Plane).real E)) := by
  have hw : Tendsto (U.wAt ω ∘ b) atTop (𝓝 (A.layout u).board.w) := hb.fst_nhds.fst_nhds
  have hr : Tendsto (U.rAt ω ∘ b) atTop (𝓝 (A.layout u).board.r) := hb.fst_nhds.snd_nhds
  simp only [A.panel_eq,A.sheet_eq,measureReal_def,Measure.restrict_apply he]
  refine area_limit (E := fun j ↦ E ∩ domain (U.wAt ω (b j)) (U.rAt ω (b j)))
    (S := E ∩ domain u.val.1.1 u.val.1.2) (M := volume) (Z := boxPlane δ) compact_plane.measurableSet
    compact_plane.measure_lt_top.ne (fun j ↦ he.inter (domain_meas _ _))
    (he.inter (domain_meas _ _)) (fun j ↦ inter_subset_right.trans (A.bounded_domain (b j))) ?_
  filter_upwards [generic_plane (A.layout u).field 0] with p ⟨h,k⟩
  rw [add_zero] at k
  have hz : Tendsto (fun _ : ℕ ↦ p) atTop (𝓝 p) := tendsto_const_nhds
  filter_upwards [fixed_domain (A.Frame u) hw hr hz h k] with j hj
  exact and_congr_right fun _ ↦ hj

end Admitted
end PMix.Reversal.Atlas
