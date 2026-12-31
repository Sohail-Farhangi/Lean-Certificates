module

public import PCoeff.PlantPrice

/-! # The finite list of words used in a schedule -/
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


def collect {β : Type} (D : Site β) (i : D.letters) : Bundle β :=
  ⟨D.len,D.pos,D.word i⟩

def stock := Set.range (collect F.site) ∪ {w | some w ∈ Set.range S}

theorem stock_finite (h : (Set.range S).Finite) : (stock F S).Finite := by
  have hf : (Set.range (collect F.site)).Finite := by
    change (Set.range (fun i : ι ↦ collect F.site i)).Finite
    exact Set.finite_range _
  exact hf.union (h.preimage (Option.some_injective _).injOn)

theorem in_stock (j : ℕ) (i : (sites F S j).letters) :
    collect (sites F S j) i ∈ stock F S := by
  unfold sites at *
  generalize he : S j = s at *
  cases s with
  | none => exact Or.inl ⟨i,rfl⟩
  | some w => exact Or.inr ⟨j,he⟩

end Plant


end Radial

end PMix.Fixed
