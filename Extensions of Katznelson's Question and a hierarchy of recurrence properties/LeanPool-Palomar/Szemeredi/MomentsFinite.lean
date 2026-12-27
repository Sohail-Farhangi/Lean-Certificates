module

public import Szemeredi.MomentsReduce
public import Mathlib.Order.Preorder.Finite

@[expose] public section
noncomputable section
open MeasureTheory Filter Szemeredi.Backward
open scoped Topology RealInnerProductSpace
open Set MeasurableSpace
open TopologicalSpace
namespace Szemeredi.Moments.Grid
open Szemeredi.Graph (Cell FaceAction coordinate field Hierarchy Motion)
open Szemeredi.Seeds (RelativeTo localField le_localField)

variable {J X S : Type} [mx : MeasurableSpace X] [Semigroup S]
  {ρ ν ω β : ProbabilityMeasure (Cell J X)}
  {D : FaceAction S J X} {q : Ultrafilter S}


attribute [local instance] Ultrafilter.mul
open Sections (block Local)
open Szemeredi.Graph (field_le)
variable [Countable J] [PartialOrder J] [DecidableEq J] [TopologicalSpace X]
    [CompactSpace X] [MetrizableSpace X] [SecondCountableTopology X] [BorelSpace X]
    [StandardBorelSpace X] [Nonempty X]
    {I : Type} [Fintype I] {K : I → Set J} {H : Cell J X → ℝ} {A B : Finset J}


/-! ## All finite conditional moments -/

omit [StandardBorelSpace X] [Nonempty X] [CompactSpace X] [MetrizableSpace X]
  [PartialOrder J] [DecidableEq J] in
theorem Reduced.start {g : I → Cell J X → ℝ}
    (hm : ∀ i, Measurable[field X (K i)] (g i)) (hb : ∀ i x, ‖g i x‖ ≤ 1)
    (ha : ∀ i, K i ⊆ (A : Set J)) (he : H = fun x => ∏ i, g i x)
    (hr : Stationary D q ρ H) (hw : Stationary D q ν H) :
    Reduced D q ρ ν K H A := by
  let f : I → Cell J X × Unit → ℝ := fun i z => g i z.1
  have hf : Local (keep A K) f := by
    refine ⟨fun i => ?_, fun i z => hb i z.1⟩
    rw [keep, inter_eq_self_of_subset_left (ha i)]
    let _ : MeasurableSpace (Cell J X) := field X (K i)
    exact (hm i).comp measurable_fst
  let τ : Measure Unit := Measure.dirac ()
  have e : block τ f = H := by
    ext x
    rw [he]
    simp [block, f, τ]
  have hmeas : Measurable[field X (A : Set J)] H := by
    rw [he]
    let _ : MeasurableSpace (Cell J X) := field X (A : Set J)
    exact Sections.prod_meas _ (fun i => (hm i).mono (field_mono (ha i)) le_rfl)
  have hc (ν : ProbabilityMeasure (Cell J X)) : Conditional ν A H H := by
    have hi : Integrable H (ν : Measure (Cell J X)) :=
      Integrable.of_bound (hmeas.mono (field_le _) le_rfl).aestronglyMeasurable 1
        (Eventually.of_forall fun x => by rw [he]; exact Sections.prod_bound _ fun i => hb i x)
    exact EventuallyEq.of_eq (condExp_of_stronglyMeasurable (field_le _)
      hmeas.stronglyMeasurable hi)
  exact Reduced.witness (τ := τ) hf (by rw [e]; exact hr) (by rw [e]; exact hw)
    (by rw [e]; exact hc ρ) (by rw [e]; exact hc ν)


set_option maxHeartbeats 950000 in
theorem Reduced.run (ha : Assumptions D q ρ ν K)
    (hl : IsLowerSet (A : Set J)) (hB : IsLowerSet (B : Set J))
    (hsub : B ⊆ A) (hf : ∀ j ∈ A, j ∉ B → FreeOn ν j)
    (h : Reduced D q ρ ν K H A) : Reduced D q ρ ν K H B := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases he : A ⊆ B
    · rw [Finset.Subset.antisymm hsub he]
      exact h
    obtain ⟨j, hj, hj'⟩ := Finset.exists_maximal (Finset.sdiff_nonempty.mpr he)
    obtain ⟨hjA, hjB⟩ := Finset.mem_sdiff.mp hj
    have hmax : IsMax (⟨j, hjA⟩ : A) := by
      intro k hk
      exact hj' (Finset.mem_sdiff.mpr ⟨k.property, fun hkB => hjB (hB hk hkB)⟩) hk
    have hl' : IsLowerSet ((A.erase j) : Set J) := by
      intro a b hab hb
      obtain ⟨hbn, hbA⟩ := Finset.mem_erase.mp hb
      refine Finset.mem_erase.mpr ⟨fun e => hbn ?_, hl hab hbA⟩
      subst b
      have hle : a ≤ j := hmax (show (⟨j,hjA⟩ : A) ≤ ⟨a,hbA⟩ from hab)
      exact le_antisymm hle hab
    exact ih _ (Finset.erase_ssubset hjA) hl'
      (fun k hk => Finset.mem_erase.mpr ⟨fun e => hjB (e ▸ hk), hsub hk⟩)
      (fun k hk => hf k (Finset.mem_erase.mp hk).2)
      (h.erase ha hl ⟨j, hjA⟩ hmax (hf j hjA hjB))

/-- Finite conditional moments with no local elimination hypotheses.
The same version works under both laws, is measurable on the retained
coordinates, and is invariant on both limiting graphs. -/
theorem finite_moments (ha : Assumptions D q ρ ν K)
    (hl : IsLowerSet (A : Set J)) (hB : IsLowerSet (B : Set J))
    (hsub : B ⊆ A) (hf : ∀ j ∈ A, j ∉ B → FreeOn ν j)
    {g : I → Cell J X → ℝ}
    (hm : ∀ i, Measurable[field X (K i)] (g i)) (hb : ∀ i x, ‖g i x‖ ≤ 1)
    (hk : ∀ i, K i ⊆ (A : Set J)) (he : H = fun x => ∏ i, g i x)
    (hr : Stationary D q ρ H) (hw : Stationary D q ν H) :
    ∃ F : Cell J X → ℝ, Measurable[field X (B : Set J)] F ∧
      (∀ x, ‖F x‖ ≤ 1) ∧ Stationary D q ρ F ∧ Stationary D q ν F ∧
      Conditional ρ B H F ∧ Conditional ν B H F := by
  have h := (Reduced.start hm hb hk he hr hw).run ha hl hB hsub hf
  cases h with
  | @witness T mt _ τ _ f hu sr sw cr cw =>
    refine ⟨block τ f, ?_, Sections.block_bound hu.2, sr, sw, cr, cw⟩
    let _ : MeasurableSpace (Cell J X) := field X (B : Set J)
    refine Sections.block_meas τ (fun i => ?_)
    refine (hu.1 i).comp (show Measurable[_, (field X (keep B K i)).prod mt]
      (@id (Cell J X × T)) from ?_)
    exact (measurable_fst.mono le_rfl (field_mono inter_subset_right)).prodMk measurable_snd

end Szemeredi.Moments.Grid
