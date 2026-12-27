module

public import Szemeredi.MomentsEntry

@[expose] public section
noncomputable section
open MeasureTheory Filter Szemeredi.Backward
open scoped Topology RealInnerProductSpace
open Set MeasurableSpace TopologicalSpace
namespace Szemeredi.Moments.Grid
open Szemeredi.Graph (Cell Face FaceAction coordinate field Hierarchy Motion field_le)
open Szemeredi.Seeds (RelativeTo localField le_localField observed observed_pi)
open Szemeredi.Seeds.Grid (Node support cell address origin support_cell cell_address cell_of_le)

variable {d : ℕ} {X S : Type} [mx : MeasurableSpace X] [Semigroup S]
  {ρ ν : ProbabilityMeasure (Cell (Face d) X)} {α β : ProbabilityMeasure (Cell (Node d) X)}
  {D : FaceAction S (Face d) X} {q : Ultrafilter S}
  {Z : Type} [mz : MeasurableSpace Z] {L : Cell (Face d) X → Z}
open Szemeredi.Graph (cylinders cylinders_gen)

attribute [local instance] Ultrafilter.mul

open ProbabilityTheory
variable {J : ProbabilityMeasure (Pair (Face d) X)} {ℓ : Cell (Face d) X → Z}
  [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Z] [Nonempty Z]


/-! ## Equivariance and stationary entrance at a witness -/

theorem Entry.equivariant (h : Entry J ρ ν α β L ℓ) (H : GridLaw ρ ν α β)
    {R : Cell (Face d) X → Cell (Face d) X} {σ : Z → Z}
    {k : Cell (Node d) X → Cell (Node d) X}
    (hr : Measurable R) (hs : Measurable σ)
    (hk : MeasurePreserving k (α : Measure _) (α : Measure _))
    (hg : MeasurePreserving k (β : Measure _) (β : Measure _))
    (hv : ∀ s x, view s (k x) = R (view s x))
    (hl : ∀ y, L (R y) = σ (L y)) :
    ∀ᵐ w ∂(ν : Measure _), ℓ (R w) = σ (ℓ w) := by
  obtain ⟨r,hr',h₁,h₂⟩ := h.recovery
  let a : (Off d → Z) → Off d → Z := fun z i => σ (z i)
  have ha : Measurable a := Measurable.of_eval fun i => hs.comp (measurable_pi_apply i)
  have hp := punctured_meas h.label
  have he : punctured L ∘ k = a ∘ punctured L := by
    funext x i
    exact (congrArg L (hv i.val x)).trans (hl _)
  have he₀ : (L ∘ view 0) ∘ k = σ ∘ L ∘ view 0 :=
    funext fun x => (congrArg L (hv 0 x)).trans (hl _)
  have he' := Trace.equivariant_old hp hp h.same hr' h₁ h₂ hs ha hg hk
    (EventuallyEq.of_eq he) (EventuallyEq.of_eq he) (EventuallyEq.of_eq he₀)
  rw [← H.witness.map_eq]
  refine (ae_map_iff H.witness.measurable.aemeasurable
    (measurableSet_eq_fun (h.meas.comp hr) (hs.comp h.meas))).mpr ?_
  filter_upwards [he'] with x hx
  exact (congrArg ℓ (hv 0 x).symm).trans hx

variable [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
  [SecondCountableTopology X] [BorelSpace X]

variable {ρ ν : ProbabilityMeasure (Cell (Face (d+1)) X)}
  {α β : ProbabilityMeasure (Cell (Node (d+1)) X)}
  {D : FaceAction S (Face (d+1)) X} {L : Cell (Face (d+1)) X → Z}

theorem GridLaw.entry
    (H : GridLaw ρ ν α β) (h : Hierarchy ρ ν)
    (hr : D.consistent ρ) (hw : D.consistent ν)
    (ht : D.motion.Sends ρ ρ q) (hs : D.motion.Sends ν ρ q) (hi : q * q = q)
    (hL : Measurable[((D.proper hr).join ht).factor] L)
    (hl : Measurable[mz.comap L] ((D.proper hr).join ht).label) :
    ∃ ℓ, Entry (Szemeredi.Graph.limit q (D.motion.graph ν)) ρ ν α β L ℓ := by
  obtain ⟨ℓ,he⟩ := H.trace h hr hw ht hs hi hL hl
  exact ⟨ℓ, Entry.of_graph (V := view 0 ∘ Prod.snd) H
    (hL.mono ((D.proper hr).join ht).factor_le le_rfl) inputs_mp (H.joint D q) he⟩

/-- No replicated grid is needed as input. This is the entrance result
for a pair of hierarchical laws and a full stationary label. -/
theorem entry_exists (h : Hierarchy ρ ν) (hr : D.consistent ρ) (hw : D.consistent ν)
    (ht : D.motion.Sends ρ ρ q) (hs : D.motion.Sends ν ρ q) (hi : q * q = q)
    (hL : Measurable[((D.proper hr).join ht).factor] L)
    (hl : Measurable[mz.comap L] ((D.proper hr).join ht).label) :
    ∃ α β ℓ, GridLaw ρ ν α β ∧ Entry (Szemeredi.Graph.limit q (D.motion.graph ν)) ρ ν α β L ℓ := by
  obtain ⟨α,β,H⟩ := Szemeredi.Seeds.Grid.exists_gridLaw h
  obtain ⟨ℓ,he⟩ := H.entry h hr hw ht hs hi hL hl
  exact ⟨α,β,ℓ,H,he⟩

end Szemeredi.Moments.Grid
