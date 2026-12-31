module

public import PMix.SingularSlice
public import PMix.TrailRead

/-! # Factoring the distance test through a passive measurable projection -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Matrix
namespace PMix.Reversal
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Sectors PMix.Variation PMix.Zip

variable {n : ℕ} {h x : Row (n+2)} {σ δ : ℝ}

variable {w r : Row (n+2)} {p q : Plane} {l : List (Fin (n+2))}

theorem past_law_via {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] {m : Measure X} {ρ : CouplingSpace} {d : ℕ → X → ℝ}
    (L : PastCoupling m ρ d) (i : ℕ) (J : ProbabilityMeasure PastState)
    {η : Measure Y} {η' : Measure Z} {f : Y → X × Plane} {g : Y → Z} {l : Z → PastState}
    (hf : MeasurePreserving f η L.θ) (hg : MeasurePreserving g η η')
    (hl : MeasurePreserving l η' J)
    (h : ∀ᵐ p ∂η, ((f p).2,d i (f p).1) = l (g p)) :
    L.laws i = J := by
  have hm : Measurable (fun p : X × Plane ↦ (p.2,d i p.1)) :=
    measurable_snd.prodMk ((L.measurable i).comp measurable_fst)
  apply ProbabilityMeasure.toMeasure_injective
  change (L.θ : Measure (X × Plane)).map (fun p ↦ (p.2,d i p.1)) = _
  rw [← hf.map_eq,Measure.map_map hm hf.measurable]
  exact (Measure.map_congr h).trans (hl.comp hg).map_eq

end PMix.Reversal
