module

public import NilBohr.AlweissWeightedCircleTower

/-!
# Reduction of the reverse implications to a geometric orbit theorem

The weighted polynomial group, integer-valued subgroup, compact quotient,
shift action, and minimal subsystem through each point are constructed in
Lean. The remaining input says that such minimal subsystems are conjugate to
translations on compact nilmanifolds. It involves no arithmetic recurrence
or approximation statements. The point and multiple return tests follow
from the scalar observable and the quantitative matrix decoder.
-/

@[expose] public section
noncomputable section

namespace NilBohr.PolyGroup

open PolynomialRounding TopologicalSpace ProLimits NilSystems ReverseModels Alweiss
open scoped Manifold ContDiff

/-- Geometric identification of minimal subsystems of the weighted polynomial
shift modulo integer-valued matrices. The implication about integer values,
together with `Level.lattice`, gives equality of the subgroup with the
integer-valued subgroup. -/
def MinimalShiftInput : Prop :=
  ∀ {n : ℕ} {a : Fin n → ℕ} (ha : StrictMono a) (M : Level ha.monotone),
    (∀ A ∈ M.H, IntegerValued A.mat) →
    ∀ (Z : Type) [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [Nonempty Z]
      (R : Z ≃ₜ Z) (g : Z → M.Space), Submodel R M.action g → IsNil Z R

/-- Compact Hausdorff models of nilrotations are metrizable. -/
theorem metrizable_of_nil {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    {R : Z ≃ₜ Z} (h : IsNil Z R) : MetrizableSpace Z := by
  obtain ⟨M, e, _⟩ := h
  let : IsTopologicalGroup M.G := topologicalGroup_of_lieGroup 𝓘(ℝ, M.E) ∞
  let : SecondCountableTopology (M.G ⧸ M.Γ) := inferInstance
  let : SecondCountableTopology Z := e.isEmbedding.secondCountableTopology
  infer_instance

/-- The geometric identification alone implies the model used by the decoder. -/
theorem orbit_of_minimal_shift (hs : MinimalShiftInput) : OrbitInput IsNil := by
  intro n a ha B hB
  let V := Finset.univ.sup a
  have hv (i : Fin n) : a i ≤ V := Finset.le_sup (f := a) (Finset.mem_univ _)
  obtain ⟨M,ht,hM⟩ := full_tower ha.monotone hv
  let : CompactSpace M.Space := M.compact
  let : T2Space M.Space := M.hausdorff
  obtain ⟨x,F,hF,hseq⟩ := level_observation M hM B hB
  obtain ⟨Z,t,c,b,R,g,hg,z,hz⟩ := ht.minimal_model x
  let : Nonempty Z := ⟨z⟩
  have hnil := hs ha M hM Z R g hg
  refine ⟨Z,t,c,metrizable_of_nil hnil,⟨z⟩,R,hnil,hg.minimal,z,F ∘ g,hF.comp hg.cont,?_⟩
  intro d
  rw [Function.comp_apply, hg.intertwines.iterate_right d z, hz, hseq]

/-- Proposition 4.2 reduced to two geometric assertions about coordinates
and the structure of the minimal polynomial subsystems. -/
theorem proposition_4_2_of_geometry (hc : CoordinateInput) (hs : MinimalShiftInput)
    (S : Set ℕ) :
    (NilBohrRecurrent S ↔ Pointwise (IsPro IsNil) S) ∧
    (Pointwise (IsPro IsNil) S ↔ Multiple (IsPro IsNil) S) :=
  proposition_4_2_of_coordinates hc (orbit_of_minimal_shift hs) S

end NilBohr.PolyGroup
