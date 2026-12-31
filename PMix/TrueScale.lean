module

public import PMix.TrueInverse

/-! # The normalized tower image has exactly planar area -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Matrix
namespace PMix.Reversal
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Sectors PMix.Variation PMix.Zip

variable {n : ℕ} {h x : Row (n+2)} {σ δ : ℝ}

namespace Stage
variable (V : Stage x h σ) {p q : Plane} {i : Fin (n+2)} {m : ℕ}

theorem domain_pull (H : 0 < total h) :
    planeStretch (total h) ⁻¹' domain (total h • V.width) (unitHeight h) = domain V.width h := by
  ext p
  change (∃ i, total h * p.1 ∈ piece (reversal (n+1)).top (total h • V.width) i ∧
    (total h)⁻¹ * p.2 ∈ Ico 0 (unitHeight h i)) ↔ _
  simp only [domain,mem_ofPred_eq,piece_smul H,unitHeight,mem_Ico,
    Pi.smul_apply,smul_eq_mul,mul_nonneg_iff_of_pos_left (inv_pos.mpr H),
    mul_lt_mul_iff_right₀ (inv_pos.mpr H)]

def scan : Plane → Plane := planeStretch (total h) ∘ V.unflat

theorem scan_area (hx : Normalized x) (H : 0 < total h) :
    MeasurePreserving V.scan (μ.prod μ)
      (volume.restrict (domain (total h • V.width) (unitHeight h))) := by
  have he := (planeStretch_area H.ne').restrict_preimage
    (domain_meas (total h • V.width) (unitHeight h))
  rw [V.domain_pull H] at he
  exact he.comp (V.unflat_area hx)

theorem scan_valid (hx : Normalized x) (H : 0 < total h) (hp : p ∈ squareUnit) :
    V.scan p ∈ domain (total h • V.width) (unitHeight h) := by
  have he := (V.right_flat hx hp).1
  rwa [← V.domain_pull H] at he

end Stage
end PMix.Reversal
