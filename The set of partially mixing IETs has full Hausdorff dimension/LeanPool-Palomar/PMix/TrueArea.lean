module

public import PMix.TrueBij

/-! # Piecewise translations preserve area on the full floor chart -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Matrix
namespace PMix.Reversal
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Sectors PMix.Variation PMix.Zip

variable {n : ℕ} {h x : Row (n+2)} {σ δ : ℝ}

namespace Stage
variable (V : Stage x h σ) {p q : Plane} {i : Fin (n+2)} {m : ℕ}

def jumps (b : Fin (n+2) × ℕ) : Plane :=
  let u := position (reversal (n+1)).top V.width b.1
  (climb x b.2 u - u,-(b.2:ℝ))

theorem jumps_mem (hp : p ∈ domain V.width h) :
    flatten x p - p ∈ range V.jumps := by
  obtain ⟨i,hi,hy⟩ := hp
  let u := position (reversal (n+1)).top V.width i
  have hu : u ∈ piece (reversal (n+1)).top V.width i :=
    ⟨le_rfl,lt_add_of_pos_right _ (V.positive _)⟩
  have he := V.flat_shift (p := (u,0)) (q := p) hu hi (V.floor_short hy).le
  refine ⟨(i,⌊p.2⌋₊),Prod.ext ?_ ?_⟩
  · change climb x ⌊p.2⌋₊ u - u = climb x ⌊p.2⌋₊ p.1 - p.1
    dsimp only at he
    linarith
  change -(⌊p.2⌋₊:ℝ) = p.2 - ⌊p.2⌋₊ - p.2
  ring

theorem flatten_embed (hx : Normalized x) :
    MeasurableEmbedding (fun p : domain V.width h ↦ flatten x p.val) := by
  have := (domain_meas V.width h).standardBorel
  exact (mflatten.comp measurable_subtype_coe).measurableEmbedding
    (fun p q he ↦ Subtype.ext (V.flat_inj hx p.property q.property he))

theorem flatten_area (hx : Normalized x) :
    MeasurePreserving (flatten x) (volume.restrict (domain V.width h)) (μ.prod μ) := by
  refine ⟨mflatten,?_⟩
  rw [← square_law]
  ext s hs
  rw [Measure.map_apply mflatten hs,Measure.restrict_apply (hs.preimage mflatten),
    Measure.restrict_apply hs]
  let Z := domain V.width h
  let f : Z → Plane := fun p ↦ flatten x p.val
  have hv := volume_translate (hs.preimage (V.flatten_embed hx).measurable)
    (MeasurableEmbedding.subtype_coe (domain_meas V.width h)) MeasurableEmbedding.id
    (V.flatten_embed hx) (countable_range V.jumps) (fun p _ ↦ V.jumps_mem p.property)
  have he : range f = squareUnit := by
    ext p
    exact ⟨by rintro ⟨q,rfl⟩; exact V.forward hx q.property,fun h ↦ by
      obtain ⟨q,hq,hh⟩ := V.flat_surj hx h
      exact ⟨⟨q,hq⟩,hh⟩⟩
  change volume (id '' (f '' (f ⁻¹' s))) = volume (Subtype.val '' (f ⁻¹' s)) at hv
  rw [image_id,image_preimage_eq_inter_range,he] at hv
  have he' : Subtype.val '' (f ⁻¹' s) = flatten x ⁻¹' s ∩ Z := by
    exact (Subtype.image_preimage_coe Z (flatten x ⁻¹' s)).trans (inter_comm _ _)
  rw [he'] at hv
  exact hv.symm

end Stage
end PMix.Reversal
