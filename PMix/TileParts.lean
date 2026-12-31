module

public import PMix.TileJump

/-! # Measurable equidecompositions by a countable family of translations -/
@[expose] public section
noncomputable section
namespace PMix.Sectors
open Set MeasureTheory
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {u : X → ℝ × ℝ} {v : Y → ℝ × ℝ}

theorem volume_parts {s : Set X} (hs : MeasurableSet s)
    {g : X → ℝ × ℝ} (hg : Measurable g)
    {D : Set (ℝ × ℝ)} (hD : D.Countable) (hcover : ∀ p ∈ s, g p ∈ D)
    (hu : MeasurableEmbedding u) :
    volume (u '' s) = ∑' d : D, volume (u '' (s ∩ {p | g p = d.val})) := by
  have := hD.to_subtype
  have he : u '' s = ⋃ d : D, u '' (s ∩ {p | g p = d.val}) := by
    refine Subset.antisymm ?_ (iUnion_subset fun _ ↦ image_mono inter_subset_left)
    rintro _ ⟨p,hp,rfl⟩
    exact mem_iUnion.mpr ⟨⟨g p,hcover p hp⟩,p,⟨hp,rfl⟩,rfl⟩
  rw [he]
  apply measure_iUnion
  · intro a b hab
    apply Set.disjoint_left.mpr
    rintro _ ⟨p,hp,rfl⟩ ⟨q,hq,hh⟩
    obtain rfl := hu.injective hh
    exact hab (Subtype.ext (hp.2.symm.trans hq.2))
  exact fun d ↦ hu.measurableSet_image.mpr
    (hs.inter (measurableSet_eq_fun hg measurable_const))

theorem volume_translate {s : Set X} (hs : MeasurableSet s)
    (hu : MeasurableEmbedding u) (hv : MeasurableEmbedding v)
    {f : X → Y} (hf : MeasurableEmbedding f)
    {D : Set (ℝ × ℝ)} (hD : D.Countable) (hcover : ∀ p ∈ s, v (f p) - u p ∈ D) :
    volume (v '' (f '' s)) = volume (u '' s) := by
  have h := ((hv.measurable.comp hf.measurable).sub hu.measurable)
  rw [← image_comp,volume_parts hs h hD hcover (hv.comp hf),
    volume_parts hs h hD hcover hu]
  exact tsum_congr fun d ↦ jump_volume f s d.val

end PMix.Sectors
