module

public import PMix.TrueSource

/-! # Two-sided coordinate identities for the normalized chart -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Matrix
namespace PMix.Reversal
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Sectors PMix.Variation PMix.Zip

variable {n : ℕ} {h x : Row (n+2)} {σ δ : ℝ}

namespace Stage
variable (V : Stage x h σ) {p q : Plane} {i : Fin (n+2)} {m : ℕ}

theorem stretch_source (H : 0 < total h) (p : Plane) :
    source x (total h) (planeStretch (total h) p) = flatten x p := by
  simp [source,planeStretch,inv_mul_cancel_left₀ H.ne',mul_inv_cancel_left₀ H.ne']

theorem source_scan (hx : Normalized x) (H : 0 < total h) (hp : p ∈ squareUnit) :
    source x (total h) (V.scan p) = p :=
  (stretch_source H _).trans (V.right_flat hx hp).2

theorem scan_source (hx : Normalized x) (H : 0 < total h)
    (hp : p ∈ domain (total h • V.width) (unitHeight h)) :
    V.scan (source x (total h) p) = p ∧ source x (total h) p ∈ squareUnit := by
  let r := ((total h)⁻¹*p.1,total h*p.2)
  have he : planeStretch (total h) r = p := by
    simp [r,planeStretch,inv_mul_cancel_left₀ H.ne',mul_inv_cancel_left₀ H.ne']
  have hu : r ∈ domain V.width h := by
    rw [← V.domain_pull H,mem_preimage,he]
    exact hp
  change planeStretch _ (V.unflat (flatten x r)) = p ∧ flatten x r ∈ squareUnit
  rw [V.left_flat hx hu]
  exact ⟨he,V.forward hx hu⟩

end Stage
end PMix.Reversal
