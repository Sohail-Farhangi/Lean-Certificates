module
public import Katznelson.SwitchBoard

/-! Vertical invariance of the combined high signal when a gate is not fully open, in either orientation. -/
@[expose] public section
noncomputable section
namespace Katznelson.Switches
open Finset Palette Probes Spin FiniteRotation
open scoped Real ComplexConjugate

variable {I : Type} {B : I → ℕ} {f g : Board B}
    {i : I} {b : Fin (B i)} {m : ℕ} {ε δ : ℝ}

structure Lift (i : I) (b : Fin (B i)) (m : ℕ) (ε : ℝ) (f g : Board B) : Prop where
  still : ∀ j, j ≠ i → g j = f j
  action : Push b m ε (f i) (g i)

theorem Lift.erase (h : Lift i b m ε f g) (hp : ∃ j < b, 2 ≤ scores (f i) j) :
    brightness g = brightness f ∧ beams g = beams f := by
  suffices h' : ∀ c, brightness g c = brightness f c ∧ beams g c = beams f c from
    ⟨funext fun c => (h' c).1,funext fun c => (h' c).2⟩
  rintro ⟨l,k⟩
  by_cases he : l = i
  · subst l
    exact h.action.hide hp k
  simp [brightness,beams,h.still l he]

theorem Lift.guarded (h : Lift i b m ε f g) (D : Blender (Cell B) 2 δ)
    (hp : (port (f i) b).1 ≠ full ∨ (port (g i) b).1 ≠ full) :
    head D g = head D f ∧ light g = false ∧ light f = false := by
  have hh : angle (scores (f i)) b ≠ full := by
    change angle (scores (f i)) b ≠ full ∨ angle (scores (g i)) b ≠ full at hp
    rwa [h.action.start le_rfl,or_self] at hp
  obtain ⟨j,hj,hf,hg⟩ := h.action.guard hh
  obtain ⟨hb,he⟩ := h.erase ⟨j,hj,hf.le⟩
  exact ⟨by rw [head,head,hb,he],light_off hg.le,light_off hf.le⟩

end Katznelson.Switches
end
