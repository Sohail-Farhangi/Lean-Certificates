module

public import PCoeff.IslandCost
public import PCoeff.PlantInsertion

public import PCoeff.PlantModel
public import PCoeff.PlantSchedule
public import PCoeff.BedCost

/-! # Models of arbitrarily small cost via the single-copy schedules -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Return
open PMix.Rauzy Pressure Matrix Finset Real
open scoped Matrix
variable {k N n m : ℕ} {r p : Rows (Fin k)} {A J l v : List (Arrow (Fin k))}

variable (C : Cut r A J)

open Radial Radial.Upper PMix.SectionMap
variable {x y z : Space k}

open PMix.Tree PMix.Tree.Branches
variable {a δ c : ℝ}

variable (M : Margin r A J a)

open Suspend PMix.Marker
variable (hs : Standard r) (hc : Clean (A++J))

open Radial.Plant Radial.Site Radial.Charts
variable {ι : Type} [Fintype ι] {p₀ ε : ℝ} (F : Free (gauge C M) p₀ ι)
  (S : ℕ → Option (Bundle (Gaps r A J))) {E : List ι → ℕ → List ι → Prop}

open Beds
variable (b : Bundle (Gaps r A J)) (Y : ℤ → Bundle (Gaps r A J))
  {Q D : ℕ → ℕ} {R : Set (ℕ × ℕ)} {Z : ℕ} (T : Layout (Beds.length Q) δ Z D R)



theorem island_model {s : Set (Space k)} (hY : (Set.range Y).Finite)
    (hQ : ∀ i, i < Q i) (hp : a ≤ p₀) (he : 0 < ε)
    (h : ∀ {P K}, Islands.Layout Q P K →
      TestsFor C M F (Islands.plan Y Q P) s) :
    Nonempty (Model (charts C M hs hc) p₀ ε s) := by
  obtain ⟨K,hcost⟩ := Islands.cost Y hY (debit (gauge C M) p₀) rfl he
  obtain ⟨P,hP⟩ := Islands.arrange hQ K
  obtain ⟨E,hr,ho⟩ := h hP
  obtain ⟨_,_,⟨T'⟩⟩ := plant_schedule C M hs hc F _ (Islands.finite_plan Y hY Q P)
    hp he (hcost hP)
  exact model_of_tests C M hs hc F _ T' hr he ho

end Return

end PMix.Fixed
