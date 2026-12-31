module

public import PMix.GapCover
public import PMix.Initial

/-! # Relative width cylinders as projective images -/
@[expose] public section
noncomputable section
open Matrix Set PMix.SectionMap
open scoped Matrix
namespace PMix.Rauzy

variable {k : ℕ} {x y : Fin k → ℝ} {p q r : Rows (Fin k)}
  {l v : List (Arrow (Fin k))}

theorem Walk.slice_normal (h : Walk p l q) (hx : x ∈ slice l) : Normalized x :=
  ⟨(h.mem_raw.mp hx.1).choose_spec.positive,hx.2.2⟩

theorem normalized_to_simplex (hx : Normalized x) : x ∈ simplex k :=
  ⟨fun i ↦ (hx.1 i).le, hx.2⟩

theorem Walk.project_inj (h : Walk p l q) :
    InjOn (project (product ℝ l)) (simplex k) := by
  have hu := Matrix.nonsing_inv_mul (product ℝ l)
    (by rw [h.det_product]; exact isUnit_one)
  intro a ha b hb he
  rw [← project_inverse hu ha.2 (SectionMap.mass_pos h.positiveColumns.col ha).ne',
      ← project_inverse hu hb.2 (SectionMap.mass_pos h.positiveColumns.col hb).ne',he]

theorem Walk.project_cont (h : Walk p l q) :
    ContinuousOn (project (product ℝ l)) (simplex k) :=
  fun _ hx ↦ (differentiableAt_project (SectionMap.mass_pos h.positiveColumns.col hx).ne').continuousAt.continuousWithinAt

theorem Walk.slice_into (h : Walk p l q) (hx : x ∈ simplex k) (hy : x ∈ raw v) :
    project (product ℝ l) x ∈ slice (l ++ v) := by
  have hc := h.positiveColumns
  refine ⟨?_,mapsTo_project hc.nonneg hc.col hx⟩
  unfold project
  apply raw_smul _ (inv_pos.mpr (SectionMap.mass_pos hc.col hx))
  rw [raw_append]
  exact mem_image_of_mem _ hy

variable [NeZero k]

theorem pos_normalized (hx : ∀ i, 0 < x i) : Normalized (normalize x) := by
  have hsum : 0 < ∑ i, x i := Finset.sum_pos (fun i _ ↦ hx i) Finset.univ_nonempty
  refine ⟨fun i ↦ mul_pos (inv_pos.mpr hsum) (hx i),?_⟩
  simp only [SectionMap.normalize,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,inv_mul_cancel₀ hsum.ne']

theorem Walk.slice_project (h : Walk p l q) (g : Walk q v r) :
    project (product ℝ l) '' slice v = slice (l ++ v) := by
  refine Set.Subset.antisymm (image_subset_iff.mpr (fun _ hx ↦ h.slice_into hx.2 hx.1)) ?_
  rintro z ⟨hz,hs⟩
  rw [raw_append] at hz
  obtain ⟨w,hw,rfl⟩ := hz
  have hp := (g.mem_raw.mp hw).choose_spec.positive
  have ht : 0 < ∑ i, w i := Finset.sum_pos (fun i _ ↦ hp i) Finset.univ_nonempty
  have hn := pos_normalized hp
  refine ⟨normalize w,⟨raw_smul hw (inv_pos.mpr ht),normalized_to_simplex hn⟩,?_⟩
  have hm : mass (product ℝ l) (normalize w) = (∑ i, w i)⁻¹ := by
    unfold SectionMap.mass SectionMap.normalize
    rw [Matrix.mulVec_smul]
    simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,hs.2,mul_one]
  rw [project,hm,SectionMap.normalize,Matrix.mulVec_smul,inv_smul_smul₀ (inv_ne_zero ht.ne')]

end PMix.Rauzy
