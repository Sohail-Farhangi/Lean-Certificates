module
public import Szemeredi.GraphTransport
public import Szemeredi.GraphSelected
public import Szemeredi.GraphLayers

@[expose] public section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward

/-! # Coding countable fields on a common compact space with exact exterior action -/

open MeasurableSpace Seeds
namespace Suffix

abbrev FaceCode (k : ℕ) := Axes k → ℕ → Bool

def scroll {k : ℕ} (g : Axes k) (y : FaceCode k) (h : Axes k) := y (h*g)

theorem scroll_meas {k : ℕ} (g : Axes k) : Measurable (scroll g) :=
  measurable_pi_iff.mpr fun h => measurable_pi_apply (h*g)

variable {k d a : ℕ} {Ω : Type} [m : MeasurableSpace Ω] {μ : ProbabilityMeasure (ShiftSpace k)}

structure Fields (Ω : Type) [m : MeasurableSpace Ω] (μ : ProbabilityMeasure (ShiftSpace k))
    (d a : ℕ) where
  ρ : ProbabilityMeasure Ω
  ω : ProbabilityMeasure Ω
  M : Face d → MeasurableSpace Ω
  le : ∀ j, M j ≤ m
  cg : ∀ j, @CountablyGenerated Ω (M j)
  mono : Monotone M
  relative : ∀ j, RelativeTo (ρ : Measure Ω) (M j) (previous M j) (lower M j)
  agree : ∀ j A, MeasurableSet[M j] A → (ρ : Measure Ω) A = (ω : Measure Ω) A
  T : Axes k → Ω → Ω
  ht : ∀ x, T 1 x = x
  ht' : ∀ g h x, T (g*h) x = T g (T h x)
  stable : ∀ g j, Measurable[M j,M j] (T g)
  ref : ∀ g, MeasurePreserving (T g) (ρ : Measure Ω) (ρ : Measure Ω)
  wit : ∀ g, MeasurePreserving (T g) (ω : Measure Ω) (ω : Measure Ω)
  row : Fin d → Ω → ShiftSpace k
  readable : ∀ i, Measurable[M (opposite i)] (row i)
  x : Ω → ShiftSpace k
  mp : MeasurePreserving x (ω : Measure Ω) (μ : Measure (ShiftSpace k))
  diag : ∀ᵐ z ∂(ω : Measure Ω), ∀ i, row i z = x z
  equiv : ∀ g i, ∀ᵐ z ∂(ρ : Measure Ω), row i (T g z) = outside k a g (row i z)

namespace Fields
variable (P : Fields Ω μ d a)

def gen (j : Face d) (n : ℕ) := @natGeneratingSequence Ω (P.M j) (P.cg j) n

def name (z : Ω) (j : Face d) : FaceCode k :=
  fun g n => Diagram.paint (P.gen j n) (P.T g z)

theorem name_equiv (z : Ω) (j : Face d) (g : Axes k) :
    P.name (P.T g z) j = scroll g (P.name z j) := by
  funext h n
  simp only [name,scroll,P.ht']


theorem name_local (j : Face d) : Measurable[P.M j] (fun z => P.name z j) := by
  have h (g : Axes k) (n : ℕ) : Measurable[P.M j] (fun z => P.name z j g n) :=
    @Measurable.comp Ω Ω Bool (P.M j) (P.M j) _ _ _
      (@Diagram.paint_meas Ω (P.M j) _ (@measurableSet_natGeneratingSequence Ω (P.M j) (P.cg j) n))
      (P.stable g j)
  let : MeasurableSpace Ω := P.M j
  apply measurable_pi_iff.mpr
  intro g
  apply measurable_pi_iff.mpr
  intro n
  exact h g n

theorem name_meas : Measurable P.name :=
  measurable_pi_iff.mpr fun j => (P.name_local j).mono (P.le j) le_rfl

theorem name_field (j : Face d) :
    (inferInstance : MeasurableSpace (FaceCode k)).comap (fun z => P.name z j) = P.M j := by
  refine le_antisymm (P.name_local j).comap_le ?_
  conv_lhs => rw [← @generateFrom_natGeneratingSequence Ω (P.M j) (P.cg j)]
  apply generateFrom_le
  rintro _ ⟨n,rfl⟩
  refine measurableSet_comap.mpr ⟨{y : FaceCode k | y 1 n = true},
    measurableSet_eq_fun (show Measurable (fun y : FaceCode k => y 1 n) from
      (measurable_pi_apply n).comp (measurable_pi_apply (1 : Axes k))) measurable_const,?_⟩
  ext z
  change Diagram.paint (P.gen j n) (P.T 1 z) = true ↔ z ∈ P.gen j n
  rw [P.ht]
  classical
  exact decide_eq_true_iff

theorem reads (i : Fin d) : ∃ r : FaceCode k → ShiftSpace k, Measurable r ∧
    P.row i = r ∘ (fun z => P.name z (opposite i)) := by
  have h := P.readable i
  rw [← P.name_field] at h
  exact h.exists_eq_measurable_comp

def read (i : Fin d) := (P.reads i).choose

theorem read_meas (i : Fin d) : Measurable (P.read i) := (P.reads i).choose_spec.1

theorem read_name (i : Fin d) (z : Ω) : P.read i (P.name z (opposite i)) = P.row i z :=
  (congrFun (P.reads i).choose_spec.2 z).symm

theorem law (j : Face d) : (P.ρ : Measure Ω).map (fun z => P.name z j) =
    (P.ω : Measure Ω).map (fun z => P.name z j) := by
  have hm := (P.name_local j).mono (P.le j) le_rfl
  ext A hA
  rw [Measure.map_apply hm hA,Measure.map_apply hm hA]
  exact P.agree j _ (P.name_local j hA)

def diagram : DiagramAt k d (FaceCode k) where
  marg j := P.ρ.map (fun z => P.name z j)
  ref := P.ρ.map P.name
  wit := P.ω.map P.name
  href j := by
    refine ⟨measurable_pi_apply _,?_⟩
    change ((P.ρ : Measure Ω).map P.name).map _ = (P.ρ : Measure Ω).map _
    rw [Measure.map_map (measurable_pi_apply _) P.name_meas]
    rfl
  hwit j := by
    refine ⟨measurable_pi_apply _,?_⟩
    change ((P.ω : Measure Ω).map P.name).map _ = (P.ρ : Measure Ω).map _
    rw [Measure.map_map (measurable_pi_apply _) P.name_meas,P.law]
    rfl
  face := opposite
  row := P.read
  meas := P.read_meas

theorem name_ref : MeasurePreserving P.name (P.ρ : Measure Ω) (P.diagram.ref : Measure _) :=
  ⟨P.name_meas,rfl⟩

theorem name_wit : MeasurePreserving P.name (P.ω : Measure Ω) (P.diagram.wit : Measure _) :=
  ⟨P.name_meas,rfl⟩

theorem hierarchy : Hierarchy P.diagram.ref P.diagram.wit :=
  hierarchy_map P.name_ref P.name_wit P.name_field P.mono P.relative P.law

end Fields
end Suffix
end Szemeredi.Graph
