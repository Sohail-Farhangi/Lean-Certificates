module

public import Szemeredi.MomentsRestrictions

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


/-! ## Restricting local sections to the remaining coordinates -/

def keep (A : Finset J) (K : I → Set J) (i : I) : Set J := K i ∩ (A : Set J)

def kept (A : Finset J) (K : I → Set J) (i : I) : Set A := Subtype.val ⁻¹' K i

theorem kept_field (X : Type) [MeasurableSpace X] (A : Finset J) (K : I → Set J) (i : I) :
    (field X (kept A K i)).comap (cut A) = field X (keep A K i) := by
  rw [field_cut]
  have he : Subtype.val '' kept A K i = keep A K i := by
    ext j
    exact ⟨fun ⟨k,hk,e⟩ => e ▸ (show k.val ∈ keep A K i from ⟨hk, k.prop⟩),
      fun h => ⟨⟨j, h.2⟩, h.1, rfl⟩⟩
  rw [he]

theorem kept_lower [PartialOrder J] (A : Finset J) (hl : ∀ i, IsLowerSet (K i)) :
    ∀ i, IsLowerSet (kept A K i) := fun i _ _ h hj => hl i h hj

theorem kept_agree (A : Finset J) (he : ∀ i D, MeasurableSet[field X (K i)] D →
    (ω : Measure (Cell J X)) D = (ρ : Measure (Cell J X)) D) :
    ∀ i D, MeasurableSet[field X (kept A K i)] D →
      (trimmed ω A : Measure (Cell A X)) D = (trimmed ρ A : Measure (Cell A X)) D := by
  intro i E hE
  have hm := Szemeredi.Graph.field_le _ _ hE
  rw [(cut_mp ω A).measure_preimage hm.nullMeasurableSet |>.symm,
    (cut_mp ρ A).measure_preimage hm.nullMeasurableSet |>.symm]
  apply he
  have hv : MeasurableSet[field X (keep A K i)] (cut A ⁻¹' E) := by
    rw [← kept_field]
    exact ⟨E,hE,rfl⟩
  exact field_mono (inter_subset_left (s := K i) (t := (A : Set J))) _ hv

variable [DecidableEq J]

def fill (A : Finset J) (b : X) (y : Cell A X) (i : J) := if hi : i ∈ A then y ⟨i,hi⟩ else b

theorem fill_meas (A : Finset J) (K : I → Set J) (i : I) (b : X) :
    Measurable[field X (kept A K i), field X (keep A K i)] (fill A b) := by
  apply measurable_iff_comap_le.mpr
  unfold field localField
  simp only [MeasurableSpace.comap_iSup]
  refine iSup_le fun j => iSup_le fun hj => ?_
  rw [coordinate, MeasurableSpace.comap_comp]
  have he : ((fun z : Cell J X => z j) ∘ fill A b) = fun y => y ⟨j,hj.2⟩ := by
    ext y
    simp [fill,show j ∈ A from hj.2]
  rw [he]
  exact le_localField (coordinate X) (S := kept A K i) (j := ⟨j,hj.2⟩) hj.1

def compress (A : Finset J) (b : X) (f : I → Cell J X × T → ℝ)
    (i : I) (z : Cell A X × T) := f i (fill A b z.1, z.2)

theorem compress_local (b : X) (h : Local (keep A K) f) :
    Local (kept A K) (compress A b f) := by
  refine ⟨fun i => ?_, fun i _ => h.2 i _⟩
  let _ : MeasurableSpace (Cell J X) := field X (keep A K i)
  let _ : MeasurableSpace (Cell A X) := field X (kept A K i)
  exact (h.1 i).comp ((fill_meas A K i b).prodMap measurable_id)

omit mx in
theorem cut_fill (A : Finset J) (b : X) (y : Cell A X) : cut A (fill A b y) = y := by
  ext i
  simp [cut,fill]

theorem compress_eval (b : X) (h : Local (keep A K) f) (x : Cell J X) (i : I) (t : T) :
    compress A b f i (cut A x,t) = f i (x,t) := by
  have hm : Measurable[field X (keep A K i)] (fun y => f i (y,t)) := by
    let _ : MeasurableSpace (Cell J X) := field X (keep A K i)
    exact (h.1 i).comp measurable_prodMk_right
  have he := hm (measurableSet_singleton (f i (x,t)))
  rw [← kept_field] at he
  obtain ⟨S, _, hs⟩ := measurableSet_comap.mp he
  have hx : cut A x ∈ S := by
    change x ∈ cut A ⁻¹' S
    rw [hs]; exact rfl
  change fill A b (cut A x) ∈ (fun y => f i (y,t)) ⁻¹' {f i (x,t)}
  rw [← hs, mem_preimage, cut_fill]
  exact hx

theorem compress_block [Fintype I] (b : X) (h : Local (keep A K) f) (x : Cell J X) :
    block τ (compress A b f) (cut A x) = block τ f x := by
  unfold block
  simp_rw [compress_eval b h]

end Szemeredi.Moments.Grid
