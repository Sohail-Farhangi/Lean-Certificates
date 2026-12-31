module

public import PMix.HistoryTransport

/-! # Countable offsets for a path of recorded pair laws -/
@[expose] public section
noncomputable section
namespace PMix.Reversal.Atlas
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.L.m} {δ : ℝ} {D : Settings U.family.A}

open MeasureTheory PMix.Zip PMix.Sectors PMix.Observation

namespace Path
variable (P : U.Path ω) (A : U.Admitted ω D δ)


theorem diagonal {ν : P.Law A} (h : P.Transport A ν)
    [IsFiniteMeasure (ν 0)]
    (ha : (ν 0).map Prod.fst ≪ (P.rows A 0).area)
    (hb : (ν 0).map Prod.snd ≪ (P.rows A 0).area)
    (vp : ∀ b, MeasurePreserving ((P.rows A 0).V.together.move b) (ν 0) (ν 0))
    (he : (P.rows A 0).VErgodic (ν 0))
    {Y : Type*} [MeasurableSpace Y] [MeasurableSpace.CountablyGenerated Y]
    {j : ∀ t, (P.rows A t).Pair → Y} (hj : ∀ t, Measurable (j t))
    (h₀ : MeasurableEmbedding (j 0))
    (hr : Returns (fun t ↦ discrepancy (ν t) (P.rows A t).H.together (j t) 1))
    {Z : Set ℝ} (hz : Z.Countable)
    (hd : ∀ᵐ p ∂ν 0, (P.rows A 0).dy p ∈ Z) :
    ∀ᵐ p ∂ν 0, p.1 = p.2 := by
  let E (t : ℕ) := ((P.from_start A t).pairs (P.rows A 0) (P.rows A t)).symm
  let g (t : ℕ) := j t ∘ E t
  have hg (t) : Measurable (g t) := (hj _).comp (E t).measurable
  have hm : MeasurableEmbedding (g 0) := h₀.comp (E 0).measurableEmbedding
  have eq : (fun t ↦ discrepancy (ν 0) (P.rows A 0).H.together (g t) (P.scale t)) =
      (fun t ↦ discrepancy (ν t) (P.rows A t).H.together (j t) 1) :=
    funext fun t ↦ (P.from_start A t).observe _ _ (P.initial A h t) (hj t)
  rw [← eq] at hr
  exact (P.rows A 0).recurrent_diagonal ha hb vp he hg hm (P.tends A) rfl hr hz hd

end Path
end PMix.Reversal.Atlas
