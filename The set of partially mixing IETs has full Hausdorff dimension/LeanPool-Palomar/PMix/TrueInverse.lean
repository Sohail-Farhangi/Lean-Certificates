module

public import PMix.TrueArea

/-! # An everywhere defined measurable coordinate map on the original square -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Matrix
namespace PMix.Reversal
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Sectors PMix.Variation PMix.Zip

variable {n : ℕ} {h x : Row (n+2)} {σ δ : ℝ}

namespace Stage
variable (V : Stage x h σ) {p q : Plane} {i : Fin (n+2)} {m : ℕ}

def unflat : Plane → Plane :=
  Function.extend (fun p : domain V.width h ↦ flatten x p.val) Subtype.val id

theorem munflat (hx : Normalized x) : Measurable V.unflat :=
  (V.flatten_embed hx).measurable_extend measurable_subtype_coe measurable_id

theorem left_flat (hx : Normalized x) (hp : p ∈ domain V.width h) :
    V.unflat (flatten x p) = p :=
  (V.flatten_embed hx).injective.extend_apply _ _ (⟨p,hp⟩ : domain V.width h)

theorem right_flat (hx : Normalized x) (hp : p ∈ squareUnit) :
    V.unflat p ∈ domain V.width h ∧ flatten x (V.unflat p) = p := by
  obtain ⟨q,hq,rfl⟩ := V.flat_surj hx hp
  rw [V.left_flat hx hq]
  exact ⟨hq,rfl⟩

theorem unflat_area (hx : Normalized x) :
    MeasurePreserving V.unflat (μ.prod μ) (volume.restrict (domain V.width h)) := by
  refine ⟨V.munflat hx,?_⟩
  rw [← (V.flatten_area hx).map_eq,Measure.map_map (V.munflat hx) mflatten]
  have he : V.unflat ∘ flatten x =ᵐ[volume.restrict (domain V.width h)] id := by
    filter_upwards [ae_restrict_mem (domain_meas V.width h)] with p hp
    exact V.left_flat hx hp
  rw [Measure.map_congr he,Measure.map_id]

end Stage
end PMix.Reversal
