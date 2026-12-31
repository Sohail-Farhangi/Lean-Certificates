module

public import PCoeff.DockEnter
public import PCoeff.DockRear

/-! # Recovering the preceding split after any prescribed walk -/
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


theorem past_full (C : Return.Cut r A J) (hs : Standard r) (hc : Clean (A++J)) :
    ∀ᵐ z ∂volume, z ∈ past r A →
      ∃ g : Gaps r A J, z ∈ past r (A++Rauzy.segment A J g.val) := by
  let _ := C.ne
  have h₀ : ∀ᵐ z : Space k ∂volume, z ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [h₀,rear_full C hs hc] with z hn hz
  intro hp
  obtain ⟨hi,ht⟩ := enter C hs hp hn
  obtain ⟨w,hw⟩ := hz ht hi
  have hy : unitVec r z ∈ past r (A++spell w) := rear_back C hs w hw
  rw [spell_one] at hy
  exact ⟨w 0,by simpa only [unit_rep ht] using past_smul hy ht⟩

theorem previous (C : Return.Cut r A J) (hs : Standard r) (hc : Clean (A++J))
    (p : Rows (Fin k)) :
    ∀ᵐ z ∂volume, ∀ v, Walk p v r → undo v z ∈ past r A →
      ∃ g : Gaps r A J, undo v z ∈ past r (A++Rauzy.segment A J g.val) := by
  rw [ae_all_iff]
  intro v
  by_cases h : Walk p v r
  · filter_upwards [(volume_inverse h).quasiMeasurePreserving.ae (past_full C hs hc)]
      with z hz
    exact fun _ ↦ hz
  exact Eventually.of_forall fun _ hv ↦ (h hv).elim

end Dock
end PMix.Fixed
