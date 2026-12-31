module

public import PMix.SectorThrough

/-! # Existence of a passage in every favorable chart -/
@[expose] public section
noncomputable section
namespace PMix.Sectors
open Set PMix.Reversal
open scoped Fin.CommRing
variable {X Γ : Type*} {g : Γ → X → X} {K : Subfield ℝ} {e : K}
    {n : ℕ} [NeZero n] {H V : Axis K g}


namespace Chart
variable {B : Board e n} (C : Chart B H V)


theorem passage : Nonempty (Passage C.slits) := by
  obtain ⟨t,ht⟩ := B.lift_exists
  have h0 : (0 : Fin n) ≠ B.narrow := by
    intro h
    have hh := B.start_lt
    rw [← h,Fin.val_zero] at hh
    exact hh.false
  refine ⟨⟨t,B.gap,B.width,B.width_pos,B.narrow,-2,0,h0,C.localX,?_,?_,?_⟩⟩
  · intro x i
    change C.localX (V.shift t (B.left C.put i x.1.val x.2.val)) = _
    rw [C.left_up i x.1.property,Board.left,C.x_pos
      (B.short x.1.property _) (B.upper i (ht _ x.2.property).1)]
  · intro x
    change H.shift B.width (V.shift (t+B.gap)
      (B.left C.put B.narrow x.1.val x.2.val)) =
      V.shift t (B.left C.put (-2) x.1.val x.2.val)
    rw [C.left_up _ x.1.property,C.left_up _ x.1.property]
    have hh := ht _ x.2.property
    change _ ∈ Ico _ _ ∧ x.2.val + ((t:ℝ) + (B.gap:ℝ)) ∈ Ico _ _ at hh
    rw [← add_assoc] at hh
    change H.shift _ (B.left _ _ _ (x.2.val + ((t:ℝ) + (B.gap:ℝ)))) = _
    rw [← add_assoc,C.across_edge x.1.property hh.1 hh.2]
  intro x i hi
  change C.localX (H.shift B.width (V.shift (t+B.gap) (B.left C.put i x.1.val x.2.val))) = _
  rw [C.left_up _ x.1.property]
  exact C.no_cross hi x.1.property (ht _ x.2.property).2

end Chart
end PMix.Sectors
