module

public import PMix.HistoryDiagonal

/-! # Stationary limit laws have the countable-offset rigidity property -/
@[expose] public section
noncomputable section
namespace PMix.Reversal.Atlas
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.L.m} {δ : ℝ} {D : Settings U.family.A}

open MeasureTheory PMix.Zip PMix.Sectors PMix.Observation

namespace Admitted
variable (A : U.Admitted ω D δ)
abbrev Frame (u : U.states ω) := (A.layout u).rows

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [IsFiniteMeasure ρ] {T : Ω → Ω}
    {g : Ω → U.states ω}
    {ν : ∀ x, Measure (A.Frame (g x)).Pair}


theorem stationary_offsets (h : MeasurePreserving T ρ ρ)
    (hl : ∀ᵐ x ∂ρ, U.Link (g x).val (g (T x)).val)
    (hm : ∀ᵐ x ∂ρ, MeasurePreserving
      (Return.pairMap (A.Frame (g x)) (A.Frame (g (T x))) (g x).val.2.1)
      (ν (T x)) (ν x))
    {Y : Type*} [MeasurableSpace Y] [MeasurableSpace.CountablyGenerated Y]
    {j : ∀ x, (A.Frame (g x)).Pair → Y}
    (hj : ∀ x, MeasurableEmbedding (j x))
    (ho : ∀ q I, Measurable fun x ↦
      discrepancy (ν x) (A.Frame (g x)).H.together (j x) 1 q I) :
    ∀ᵐ x ∂ρ, IsFiniteMeasure (ν x) →
      (ν x).map Prod.fst ≪ (A.Frame (g x)).area →
      (ν x).map Prod.snd ≪ (A.Frame (g x)).area →
      (∀ b, MeasurePreserving ((A.Frame (g x)).V.together.move b) (ν x) (ν x)) →
      (A.Frame (g x)).VErgodic (ν x) →
      ∀ Z : Set ℝ, Z.Countable → (∀ᵐ p ∂ν x, (A.Frame (g x)).dy p ∈ Z) →
      ∀ᵐ p ∂ν x, p.1 = p.2 := by
  have allSteps : ∀ᵐ x ∂ρ, ∀ i, U.Link (g (T^[i] x)).val (g (T (T^[i] x))).val ∧
      MeasurePreserving (Return.pairMap (A.Frame (g (T^[i] x)))
        (A.Frame (g (T (T^[i] x)))) (g (T^[i] x)).val.2.1)
        (ν (T (T^[i] x))) (ν (T^[i] x)) :=
    ae_all_iff.mpr fun i ↦ (h.iterate i).quasiMeasurePreserving.ae (hl.and hm)
  have hr := returns_ae (f := fun x ↦
    discrepancy (ν x) (A.Frame (g x)).H.together (j x) 1) h ho
  filter_upwards [allSteps,hr] with x hx hs
  intro hf ha hb vp he Z hz hd
  let P : U.Path ω := ⟨fun i ↦ g (T^[i] x),fun i ↦ by
    rw [Function.iterate_succ_apply']
    exact (hx i).1⟩
  let M : P.Law A := fun i ↦ ν (T^[i] x)
  have ht : P.Transport A M := by
    intro i
    let Q (y : Ω) := MeasurePreserving (Return.pairMap (A.Frame (g (T^[i] x)))
      (A.Frame (g y)) (g (T^[i] x)).val.2.1) (ν y) (ν (T^[i] x))
    change Q (T^[i+1] x)
    rw [Function.iterate_succ_apply']
    exact (hx i).2
  have : IsFiniteMeasure (M 0) := hf
  exact P.diagonal A ht ha hb vp he (j := fun i ↦ j (T^[i] x))
    (fun i ↦ (hj _).measurable) (hj x) hs hz hd

end Admitted
end PMix.Reversal.Atlas
