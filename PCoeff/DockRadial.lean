module

public import PCoeff.DockLong
public import PCoeff.LawRear

/-! # Extending a conical null estimate from a unit cap -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Dock
open PMix.Rauzy Return PMix.Marker Suspend Radial Matrix
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {A J l v t b : List (Arrow (Fin k))} {x y z : Space k}
  {g : Gaps r A J} {F G : Set (Space k × Space k)}


theorem multiples {E : Set (Space k)} (he : volume E = 0) :
    ∀ᵐ x ∂volume, ∀ n : ℕ, ((n:ℝ)+1)⁻¹ • x ∉ E := by
  rw [ae_all_iff]
  intro n
  let T : Space k →ₗ[ℝ] Space k := ((n:ℝ)+1)⁻¹ • LinearMap.id
  have hh : LinearMap.det T ≠ 0 := by
    unfold T
    rw [LinearMap.det_smul,LinearMap.det_id]
    positivity
  have hm : volume (T ⁻¹' E) = 0 := by
    rw [Measure.addHaar_preimage_linearMap _ hh,he,mul_zero]
  exact (ae_iff.mpr (measure_mono_null (fun _ h ↦ not_not.mp h) hm))

theorem arrival (C : Return.Cut r A J) (hp : Reach r p) :
    ∀ᵐ x ∂volume, (∀ i, 0 < x i) → x ∈ seen r (A++J) p := by
  let _ := C.ne
  obtain ⟨N,H⟩ := C.access
  filter_upwards [multiples (H.full_raw (C.left.append C.right) hp (tall_one k))] with x hx
  intro h
  obtain ⟨n,hn⟩ := exists_nat_gt (∑ i, x i)
  have ht : 0 < (n:ℝ)+1 := by positivity
  have hm : ((n:ℝ)+1)⁻¹ • x ∈ cap (1 : Space k) := by
    apply (cap_one _).mpr
    refine ⟨fun i ↦ mul_pos (inv_pos.mpr ht) (h i),?_⟩
    simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
    rw [inv_mul_le_iff₀ ht,mul_one]
    linarith
  have hs := seen_smul (show ((n:ℝ)+1)⁻¹ • x ∈ seen r (A++J) p from
    not_not.mp (fun hn ↦ hx n ⟨hm,hn⟩)) ht
  rwa [smul_inv_smul₀ ht.ne'] at hs

end Dock
end PMix.Fixed
