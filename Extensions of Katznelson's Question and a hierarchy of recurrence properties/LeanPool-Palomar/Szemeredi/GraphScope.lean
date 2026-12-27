module
public import Szemeredi.GraphGrid
public import Szemeredi.ArraySeparation
public import Szemeredi.GraphLayers

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward

/-! # The two exchangeable arrays on a genuine grid -/
open Seeds.Grid MeasurableSpace
namespace Replicas

variable {d : ℕ} {Y Z : Type} [my : MeasurableSpace Y] [mz : MeasurableSpace Z]
    [CountablyGenerated Z] {D : Cell (Face d) Y → Z} {B : Set ℕ} {I : Finset (Fin d)}

abbrev space (d : ℕ) (Y : Type) := Cell (Node d) Y

def codes (D : Cell (Face d) Y → Z) : Seeds.Array.Bits d (space d Y) :=
  fun a => (D ∘ view a.1) ⁻¹' natGeneratingSequence Z a.2

def zone (B : Set ℕ) (I : Finset (Fin d)) (s : Fin d → ℕ) : Prop :=
  ∀ i, s i ∈ B ∨ (i ∈ I ∧ s i = 0)

abbrev scope (D : Cell (Face d) Y → Z) (B : Set ℕ) :=
  Seeds.Array.scope (codes D) B 0

theorem code_meas (hD : Measurable D) (a) : MeasurableSet (codes D a) :=
  (hD.comp (view_meas _)) (measurableSet_natGeneratingSequence _)

omit my in
theorem scope_read {s} (hs : zone B I s) :
    Measurable[scope D B I] (D ∘ view s) := by
  apply Measurable.of_comap_le
  conv_lhs => rw [← generateFrom_natGeneratingSequence Z]
  rw [MeasurableSpace.comap_generateFrom]
  apply generateFrom_le
  rintro _ ⟨_,⟨n,rfl⟩,rfl⟩
  exact measurableSet_generateFrom ⟨(s,n),hs,rfl⟩

omit my in
theorem scope_le {p : MeasurableSpace (space d Y)}
    (h : ∀ s, zone B I s → Measurable[p] (D ∘ view s)) : scope D B I ≤ p := by
  refine generateFrom_le ?_
  rintro _ ⟨⟨s,n⟩,hs,rfl⟩
  exact h s hs (measurableSet_natGeneratingSequence n)

omit my in
theorem scope_cg : @CountablyGenerated _ (scope D B I) :=
  @CountablyGenerated.mk _ (scope D B I) ⟨_,(Set.to_countable (Seeds.Array.block B 0 I)).image (codes D),rfl⟩

theorem rename_cell (σ : Fin d → Equiv.Perm ℕ) (s : Fin d → ℕ) (i : Face d) :
    rename σ (cell s i) = cell (fun j => σ j (s j)) i := by
  apply Subtype.ext
  funext j
  by_cases h : j ∈ i.val <;> simp [rename,h]

omit my in
theorem code_rename (σ : Fin d → Equiv.Perm ℕ) (a : Seeds.Array.Addr d) :
    (fun z => z ∘ rename σ) ⁻¹' codes D a = codes D (Seeds.Array.rename σ a) := by
  have h (z : space d Y) : view a.1 (z ∘ rename σ) =
      view (Seeds.Array.rename σ a).1 z := by
    funext i
    exact congrArg z (rename_cell σ a.1 i)
  ext z
  simp only [codes,mem_preimage,Function.comp_apply,h]
  rfl

variable [CountablyGenerated (Cell (Face d) Y)]
  {ρ ν : ProbabilityMeasure (Cell (Face d) Y)}
  {α β : ProbabilityMeasure (space d Y)}

theorem subgrid (hD : Measurable D) (I : Finset (Fin d)) :
    scope D B I ≤ scope (id : Cell (Face d) Y → Cell (Face d) Y) B I := by
  apply scope_le
  intro s hs
  have h := scope_read (D := (id : Cell (Face d) Y → Cell (Face d) Y)) hs
  exact hD.comp h

theorem split (H : Moments.Grid.GridLaw ρ ν α β)
    (hD : Measurable D) (hB : B.Infinite) (hB' : Bᶜ.Infinite) (h0 : 0 ∉ B) :
    Split (α : Measure _) (scope id B) (scope D B) := by
  apply Seeds.Array.split_all hB hB' (fun _ => h0) (code_meas hD)
    (code_meas measurable_id) _ (subgrid hD)
  intro σ _
  exact ⟨_,H.exchange σ,code_rename σ,code_rename σ⟩

end Replicas
end Szemeredi.Graph
