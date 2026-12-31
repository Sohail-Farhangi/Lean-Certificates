module

public import PMix.PhaseExitNull

/-! # Compactness of character laws and support of every subsequential limit -/
@[expose] public section
noncomputable section
namespace PMix.Twist
open MeasureTheory Filter Set PMix.Components PMix.Sectors
open scoped Topology
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {m : Measure X} {ν : Measure (X × X)} {T : Motion X}

open Tower Period
open scoped ComplexConjugate Classical Matrix
variable {d : ℕ}


open PMix.Wedge PMix.Cascade PMix.Window
variable {H : ℕ → Row d} {τ : ℝ} {N : ℕ} {α : Fin d → ℂ}


theorem tuned_closed : IsClosed {z : Book d | Tuned z} := by
  have he : {z : Book d | Tuned z} =
      {z | ∀ a, ‖z a‖ = 1} ∩ {z | ∀ a b, z (a+b) = z a*z b} :=
    Set.ext fun _ ↦ ⟨fun h ↦ ⟨h.1,h.2⟩,fun h ↦ ⟨h.1,h.2⟩⟩
  rw [he,ofPred_forall,ofPred_forall]
  refine IsClosed.inter (isClosed_iInter fun a ↦ isClosed_eq
    (continuous_apply a).norm continuous_const) (isClosed_iInter fun a ↦ ?_)
  rw [ofPred_forall]
  exact isClosed_iInter fun b ↦ isClosed_eq (continuous_apply _) (by fun_prop)

theorem tuned_compact : IsCompact {z : Book d | Tuned z} :=
  (isCompact_univ_pi (fun _ : Count d ↦ isCompact_sphere (0:ℂ) 1)).of_isClosed_subset
    tuned_closed (fun z hz a _ ↦ by simp [hz.unit])

def chamber (d : ℕ) := closure (range (fun p : Row d × ProbabilityMeasure ℝ ↦
  p.2.map (record p.1)))

theorem tuned_map (r : Row d) (M : ProbabilityMeasure ℝ) :
    ∀ᵐ z ∂(M.map (record r) : Measure (Book d)), Tuned z :=
  (ae_map_iff (record_continuous r).measurable.aemeasurable tuned_closed.measurableSet).mpr
    (.of_forall (record_tuned r))

theorem chamber_compact : IsCompact (chamber d) := by
  apply isCompact_closure_of_isTightMeasureSet
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε hε
  refine ⟨_,tuned_compact,?_⟩
  rintro m ⟨ρ,⟨⟨r,M⟩,rfl⟩,rfl⟩
  exact le_trans (le_of_eq (tuned_map r M)) hε.le

end PMix.Twist
