module

public import PCoeff.LineageAdvance
public import PCoeff.LineageRel

/-! # All marked limit laws are supported on compatible characters -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Lineage

open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy PMix.SectionMap Matrix
open PMix.Fixed.Peak PMix.Fixed.Clock PMix.Fixed.Radial.Plant PMix.Fixed.Return
open scoped Matrix
variable {n : ℕ}

namespace Atlas
open PMix.Fixed PMix.Fixed.Fabric
variable {U : Atlas n} {ω : ℕ → Fin U.m} {δ : ℝ} {D : Settings U.mat}
namespace Admitted
variable (A : U.Admitted ω D δ)


open PMix.Sectors Period PMix.Twist
variable {ρ : ProbabilityMeasure (Book (n+2))} {b : ℕ → ℕ} {M : ProbabilityMeasure ℝ}

theorem sings_record (u : U.states ω) (j : ℕ) (t : ℝ) :
    (A.Frame u).Sings (record (U.roofAt ω j) t) := by
  refine ⟨record_tuned _ _,?_⟩
  intro a b he
  rw [A.roof] at he
  have he' : coord (U.roofAt ω j) a = coord (U.roofAt ω j) b := by
    apply transfer_coord (A.separated u) he
    intro v w h
    have ht := U.init.absolute.exact_time (U.route_walk ω j) U.init.valid h
    have hs := congrArg (Nat.cast : ℕ → ℝ) ht
    rw [time_eq,time_eq] at hs
    rw [roofAt,U.route_height]
    exact hs
  rw [record,record,he']

theorem sings_limit (u : U.states ω) (ht : Tendsto (marked U ω M ∘ b) atTop (𝓝 ρ)) :
    ∀ᵐ z ∂(ρ : Measure (Book (n+2))), (A.Frame u).Sings z := by
  let E := {z : Book (n+2) | (A.Frame u).Sings z}ᶜ
  have he : IsOpen E := (A.Frame u).sings_closed.isOpen_compl
  change (ρ : Measure (Book (n+2))) E = 0
  by_contra hn
  have h := ProbabilityMeasure.le_liminf_measure_open_of_tendsto ht he
  obtain ⟨j,hj⟩ := (eventually_lt_of_lt_liminf ((pos_iff_ne_zero.mpr hn).trans_le h)).exists
  apply hj.ne'
  exact (ae_map_iff (record_continuous _).measurable.aemeasurable
    (A.Frame u).sings_closed.measurableSet).mpr (.of_forall (A.sings_record u (b j)))

end Admitted

end Atlas

end PMix.Lineage
