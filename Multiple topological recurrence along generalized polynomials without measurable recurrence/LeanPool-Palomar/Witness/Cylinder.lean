module
public import Witness.Dynamics
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
/-! A generating increasing sequence of observations. The alphabet
need only be countable, and one may adjoin a common finite fiber. -/
@[expose] public section
noncomputable section
namespace Witness
open MeasureTheory Filter Set MeasurableSpace
variable {X D E : Type*} [m : MeasurableSpace X]
def cylinders (q : ℕ → X → D) : Set (Set X) :=
  {A | ∃ j, ∃ B : Set D, A = q j ⁻¹' B}

structure Exhausts (q : ℕ → X → D) : Prop where
  refines : ∀ {j k : ℕ}, j ≤ k → ∃ u : D → D, q j = u ∘ q k
  generates : m = generateFrom (cylinders q)

namespace Exhausts
variable {q : ℕ → X → D} (h : Exhausts q)
include h

theorem algebra : IsSetAlgebra (cylinders q) where
  empty_mem := ⟨0,∅,rfl⟩
  compl_mem := by
    rintro s ⟨i,B,rfl⟩
    exact ⟨i,Bᶜ,rfl⟩
  union_mem := by
    rintro s t ⟨i,B,rfl⟩ ⟨j,A,rfl⟩
    obtain ⟨f,hf⟩ := h.refines (le_max_left i j)
    obtain ⟨g,hg⟩ := h.refines (le_max_right i j)
    refine ⟨max i j,f ⁻¹' B ∪ g ⁻¹' A,?_⟩
    rw [hf,hg]; rfl

theorem dense (μ : Measure X) [IsFiniteMeasure μ] : μ.MeasureDense (cylinders q) :=
  Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite μ h.algebra h.generates

theorem meas {A : Set X} (hA : A ∈ cylinders q) : MeasurableSet A := by
  rw [h.generates]
  exact measurableSet_generateFrom hA

theorem fiber [MeasurableSpace E] [Countable E] [MeasurableSingletonClass E]
    [Countable D] :
    Exhausts (fun j (p : X × E) => (q j p.1,p.2)) := by
  constructor
  · intro j k hj
    obtain ⟨f,hf⟩ := h.refines hj
    exact ⟨Prod.map f id, by rw [hf]; rfl⟩
  · let S := cylinders (fun j (p : X × E) => (q j p.1,p.2))
    change (m.comap Prod.fst ⊔ (inferInstance : MeasurableSpace E).comap Prod.snd) =
      generateFrom S
    apply le_antisymm
    · apply sup_le
      · rw [h.generates,comap_generateFrom]
        apply generateFrom_le
        rintro A ⟨_,⟨j,B,rfl⟩,rfl⟩
        exact measurableSet_generateFrom ⟨j,Prod.fst ⁻¹' B,rfl⟩
      · rw [comap_eq_generateFrom]
        apply generateFrom_le
        rintro A ⟨B,_,rfl⟩
        exact measurableSet_generateFrom ⟨0,Prod.snd ⁻¹' B,rfl⟩
    · apply generateFrom_le
      rintro A ⟨j,B,rfl⟩
      have eq : (fun p : X × E => (q j p.1,p.2)) ⁻¹' B =
          ⋃ a ∈ B, ((q j ⁻¹' {a.1}) ×ˢ ({a.2} : Set E)) := by
        ext p
        simp [Set.mem_prod]
      rw [eq]
      exact MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun _ =>
        (h.meas ⟨j,{a.1},rfl⟩).prod (measurableSet_singleton _)

end Exhausts

theorem cylinder_induction {q : ℕ → X → D} (hq : Exhausts q)
    {μ : Measure X} [IsFiniteMeasure μ] (P : Lp ℂ 2 μ → Prop)
    (hind : ∀ j B c, P (indicatorConstLp 2 (hq.meas ⟨j,B,rfl⟩) (measure_ne_top _ _) c))
    (ha : ∀ f g, P f → P g → P (f+g)) (hc : IsClosed {x | P x}) (f) : P f := by
  refine Lp.induction (by norm_num) P ?_ (by intros f g hf hg _; exact ha _ _) hc f
  intro c A hA hμ
  rw [Lp.simpleFunc.coe_indicatorConst]
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  have he := (hq.dense μ).indicatorConstLp_subset_closure 2 c
  apply closure_minimal _ hc (he ⟨A,hA,hμ.ne,rfl⟩)
  rintro _ ⟨_,⟨j,B,rfl⟩,_,rfl⟩
  exact hind j B c

end Witness
