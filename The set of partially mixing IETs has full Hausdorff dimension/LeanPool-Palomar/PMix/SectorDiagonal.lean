module

public import PMix.SectorInterior

/-! # The two-motion graph lemma on a favorable chart -/
@[expose] public section
noncomputable section
namespace PMix.Sectors
open Set PMix.Reversal
open scoped Fin.CommRing
variable {X Γ : Type*} {g : Γ → X → X} {K : Subfield ℝ} {e : K}
    {n : ℕ} [NeZero n] {H V : Axis K g}


open MeasureTheory
namespace Chart
variable [MeasurableSpace X] [MeasurableEq X] [Countable Γ] [Nonempty Γ]
variable {B : Board e n} (C : Chart B H V)


theorem graphs_diagonal {ν : Measure (X × X)} [IsFiniteMeasure ν]
    (hm : Moves g) (hg : ∀ a, Measurable (g a))
    (hp : ∀ a, MeasurePreserving (Prod.map (g a) (g a)) ν ν)
    {F : ℕ → X → X} (hf : ∀ n, Measurable (F n))
    (hc : ∀ᵐ p ∂ν, ∃ n, p.2 = F n p.1)
    (hi : ∀ᵐ p ∂ν, C.Interior p.2) :
    ∀ᵐ p ∂ν, p.1 = p.2 :=
  joining_diagonal hg hp hf hc hm (hi.mono fun _ h ↦ C.region hm h)

end Chart
end PMix.Sectors
