module

public import Szemeredi.MomentsCompress
public import Szemeredi.MomentsParentLaw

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


open Sections (block Local)
variable {A : Finset J} {I T : Type} [mt : MeasurableSpace T] {τ : Measure T}
  {K : I → Set J} {f : I → Cell J X × T → ℝ}


variable [DecidableEq J] {j : A}


/-! ## Returning a local section to the full grid after an elimination -/

theorem erase_field (X : Type) [MeasurableSpace X] (A : Finset J) (j : A) :
    (field X {i : A | i ≠ j}).comap (cut A) = field X (A.erase j.val : Set J) := by
  rw [field_cut]
  have he : Subtype.val '' {i : A | i ≠ j} = (A.erase j.val : Set J) := by
    ext t
    simp only [Finset.mem_coe, Finset.mem_erase]
    exact ⟨fun ⟨i, hi, e⟩ => e ▸ (show i.val ≠ j.val ∧ i.val ∈ A from
      ⟨fun h => hi (Subtype.ext h), i.prop⟩), fun h =>
        ⟨⟨t, h.2⟩, fun e => h.1 (congrArg Subtype.val e), rfl⟩⟩
  rw [he]

theorem erased_field (X : Type) [MeasurableSpace X] (A : Finset J) (K : I → Set J)
    (i : I) (j : A) :
    (field X (kept A K i \ {j})).comap (cut A) =
      field X (keep (A.erase j.val) K i) := by
  rw [field_cut]
  have he : Subtype.val '' (kept A K i \ {j}) = keep (A.erase j.val) K i := by
    ext t
    simp only [keep, mem_inter_iff, Finset.mem_coe, Finset.mem_erase]
    exact ⟨fun ⟨v, hv, e⟩ => e ▸ (show v.val ∈ K i ∧ v.val ≠ j.val ∧ v.val ∈ A from
      ⟨hv.1, fun h => hv.2 (Subtype.ext h), v.prop⟩), fun h =>
        ⟨⟨t, h.2.2⟩, ⟨h.1, fun e => h.2.1 (congrArg Subtype.val e)⟩, rfl⟩⟩
  rw [he]

def liftSection (A : Finset J) (g : I → Cell A X × T → ℝ)
    (i : I) (z : Cell J X × T) := g i (cut A z.1,z.2)

theorem lift_local {g : I → Cell A X × T → ℝ}
    (h : Local (fun i => kept A K i \ {j}) g) :
    Local (keep (A.erase j.val) K) (liftSection A g) := by
  refine ⟨fun i => ?_, fun i _ => h.2 i _⟩
  rw [← erased_field]
  let _ : MeasurableSpace (Cell A X) := field X (kept A K i \ {j})
  let _ : MeasurableSpace (Cell J X) := (field X (kept A K i \ {j})).comap (cut A)
  exact (h.1 i).comp ((comap_measurable (cut A)).prodMap measurable_id)

variable [PartialOrder J] [Fintype I] [IsProbabilityMeasure τ]
  {R : Type} [MeasurableSpace R] {θ : Measure R} [IsProbabilityMeasure θ]
  {p : X → Iio j → X} {sample : (Iio j → X) × R → X}

theorem lift_conditional (hd : D.consistent ρ)
    (hi : IndependentAt (trimmed ρ A) j) (hp : Measurable p) (hr : Records (trimmed ρ A) j p)
    (hs : Measurable sample) (hk : Sampler (m := MeasurableSpace.comap p inferInstance)
      (D.marg j.val : Measure X) θ p sample) {b : X} (hf : Local (keep A K) f)
    {H : Cell J X → ℝ}
    (h : (ρ : Measure (Cell J X))[H | field X (A : Set J)] =ᵐ[(ρ : Measure _)] block τ f) :
    (ρ : Measure (Cell J X))[H | field X (A.erase j.val : Set J)] =ᵐ[(ρ : Measure _)]
      block (θ.prod τ) (liftSection A (refreshed j sample (compress A b f))) := by
  have h₁ := conditional_refresh (θ := τ) (cut_consistent hd A) hi hp hr hs hk (compress_local b hf)
  have h₂ := (cut_mp ρ A).quasiMeasurePreserving.ae_eq_comp h₁
  have hm := Sections.block_meas τ (compress_local b hf).meas
  have hint : Integrable (block τ (compress A b f)) (trimmed ρ A : Measure (Cell A X)) :=
    Integrable.of_bound hm.aestronglyMeasurable 1
      (Eventually.of_forall fun x => Sections.block_bound (compress_local b hf).2 x)
  have h₃ := (Szemeredi.Graph.pull_ce (cut_mp ρ A) (Szemeredi.Graph.field_le {i | i ≠ j})
    hint hm).trans h₂
  have h₄ : block τ (compress A b f) ∘ cut A = block τ f := funext (compress_block b hf)
  rw [h₄, erase_field] at h₃
  have he : field X (A.erase j.val : Set J) ≤ field X (A : Set J) :=
    field_mono (Finset.erase_subset _ _)
  exact (condExp_condExp_of_le he (Szemeredi.Graph.field_le _)).symm.trans
    ((condExp_congr_ae h).trans h₃)

end Szemeredi.Moments.Grid
