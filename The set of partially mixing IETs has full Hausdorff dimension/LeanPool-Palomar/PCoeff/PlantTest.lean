module

public import PCoeff.PlantNames
public import PCoeff.PlantRepair

/-! # An everywhere-valid law with the required prefix estimate -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}

open Real Pressure PMix.Tree
open scoped Classical
namespace Plant
variable {α ι : Type} [Fintype ι] {G : Gauge α} {p ε : ℝ} {n : ℕ}

open Site Charts
variable (F : Free G p ι) (S : ℕ → Option (Bundle α))


variable [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {E : List ι → ℕ → List ι → Prop}

theorem clean_paid (h : PMix.Window.RareTest F.P E) (he : 0 < ε) :
    ∃ (ν : Measure (ℕ → ι)) (g : (ℕ → ι) → ℕ → ι), IsProbabilityMeasure ν ∧
      Measurable g ∧ (∀ ω, PMix.Window.Avoids E (g ω)) ∧
      ∀ n x, ν.real (name (choices F S ∘ g) n x) ≤
        exp (ε*n) * (sample (initial (sites F S) n)).w x := by
  obtain ⟨ν,hν,ha,hp⟩ := survive h he
  obtain ⟨g,hg,hr,hb⟩ := repair ha
  refine ⟨ν,g,hν,hg,hb,fun n x ↦ ?_⟩
  refine le_trans (le_of_eq (measureReal_congr ?_)) (price_name F S hp n x)
  filter_upwards [hr] with ω hω
  exact congrArg (fun u ↦ restriction _ n (choices F S u) = x) hω

end Plant


end Radial

end PMix.Fixed
