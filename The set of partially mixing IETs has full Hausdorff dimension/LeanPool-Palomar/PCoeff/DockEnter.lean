module

public import PCoeff.DockFit
public import PCoeff.LawRear

/-! # Raw past coordinates and their normalized inlet -/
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


theorem enter (C : Return.Cut r A J) (hs : Standard r)
    (hz : z ∈ past r A) (hne : z ≠ 0) :
    unitVec r z ∈ inlet r A ∧ 0 < total r z := by
  let y := product ℝ A *ᵥ z
  have hy : y ∈ interior (Suspend.cone r) := hz
  have he : undo A y = z := cancel' C.left z
  have h₀ : y ≠ 0 := by
    intro h
    rw [h,map_zero] at he
    exact hne he.symm
  have ht := total_positive hs (interior_subset hy) h₀
  have hh := total_mono C.left hs.1 (interior_subset hy)
  rw [he] at hh
  refine ⟨⟨_,strict_unit hy ht,?_⟩,ht.trans_le hh⟩
  change unitVec r (undo A ((total r y)⁻¹ • y)) = unitVec r z
  rw [map_smul,he,unit_scale _ (inv_ne_zero ht.ne')]

theorem leave (C : Return.Cut r A J) (hs : Standard r)
    (hz : unitVec r z ∈ inlet r A) (ht : 0 < total r z) :
    z ∈ past r A := by
  obtain ⟨y,hy,he⟩ := hz
  have h₀ := (strict_branch hs.1 C.left).pos y hy
  have hh : unitVec r z ∈ past r A := by
    rw [← he]
    apply past_smul _ (inv_pos.mpr h₀)
    exact past_now C.left hy.1
  simpa only [unit_rep ht] using past_smul hh ht

end Dock
end PMix.Fixed
