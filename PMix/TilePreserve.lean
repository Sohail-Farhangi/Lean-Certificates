module

public import PMix.TilePlane
public import PMix.TileParts

/-! # Preservation of area by countably many local translations -/
@[expose] public section
noncomputable section
namespace PMix.Sectors
open Set MeasureTheory
open scoped Fin.CommRing
variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n]

namespace Board
namespace Rows
variable {B : Board e n} (C : B.Rows)


theorem preserve {f : Equiv.Perm C.Points} (hf : Measurable f)
    {D : Set (ℝ × ℝ)} (hD : D.Countable)
    (hd : ∀ p, C.read (f p) - C.read p ∈ D) :
    MeasurePreserving f C.area C.area := by
  have := C.std
  refine ⟨hf,?_⟩
  ext s hs
  have h := volume_translate (hs.preimage hf) C.embed C.embed
    (hf.measurableEmbedding f.injective) hD (fun p _ ↦ hd p)
  rw [Set.image_preimage_eq _ f.surjective] at h
  rw [Measure.map_apply hf hs,C.area_apply,C.area_apply,h]

end Rows
end Board
end PMix.Sectors
