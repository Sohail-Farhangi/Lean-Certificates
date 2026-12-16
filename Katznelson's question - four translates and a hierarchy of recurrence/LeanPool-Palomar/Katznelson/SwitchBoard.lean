module
public import Katznelson.SwitchTurn

/-! Whenever one endpoint is not bad both endpoint weight families are peaked. The high test then changes by an approximate antipode. -/
@[expose] public section
noncomputable section
namespace Katznelson.Switches
open Finset Palette Probes Spin FiniteRotation
open scoped Real ComplexConjugate

variable {I : Type} {B : I → ℕ}
abbrev Cell (B : I → ℕ) := Σ i, Fin (B i)
abbrev Board (B : I → ℕ) := ∀ i, Line (B i)

def brightness (f : Board B) (c : Cell B) := level (scores (f c.1)) c.2
def beams (f : Board B) (c : Cell B) := output (f c.1) c.2
def Bad (f : Board B) := ∀ i j, scores (f i) j < 2
def light (f : Board B) : Bool := by classical exact decide (Bad f)

@[simp] theorem light_iff (f : Board B) : light f = true ↔ Bad f := by
  classical
  simp [light]

theorem light_off {f : Board B} {i : I} {j : Fin (B i)}
    (h : 2 ≤ scores (f i) j) : light f = false := by
  apply Bool.eq_false_iff.mpr
  intro he
  exact h.not_gt ((light_iff _).mp he i j)

theorem peak {f : Board B} (h : ∃ i j, 3/2 ≤ scores (f i) j) :
    Peaked (brightness f) := by
  obtain ⟨i,j,hj⟩ := h
  obtain ⟨b,hb⟩ := reaches ⟨j,hj⟩
  exact ⟨fun c => level_mem _ _,⟨⟨i,b⟩,hb⟩⟩

theorem peaks {f g : Board B} {ε : ℝ} (he : ε ≤ 1/2)
    (h : ∀ i j, |scores (g i) j - scores (f i) j| ≤ ε)
    (hl : light f ≠ true ∨ light g ≠ true) :
    Peaked (brightness f) ∧ Peaked (brightness g) := by
  simp only [ne_eq,light_iff,Bad] at hl
  push Not at hl
  rcases hl with ⟨i,j,hij⟩|⟨i,j,hij⟩ <;>
    have hu := abs_le.mp (h i j) <;>
    exact ⟨peak ⟨i,j,by linarith⟩,peak ⟨i,j,by linarith⟩⟩

variable {δ : ℝ}

def head (D : Blender (Cell B) 2 δ) (f : Board B) :=
  D.g (brightness f) (beams f)

theorem spins (D : Blender (Cell B) 2 δ) {f g : Board B} {ε η : ℝ} (he : 0 ≤ ε)
    (het : ε ≤ 1/2) (hw : 2*ε ≤ D.tol) (hh : η ≤ D.tol)
    (h : ∀ i, Slide D.s ε η (f i) (g i))
    (hl : light f ≠ true ∨ light g ≠ true) :
    dist (head D g) (-head D f) ≤ δ := by
  obtain ⟨ha,hb⟩ := peaks het (fun i => (h i).score) hl
  rw [← minus_turn 1 (Or.inl rfl)]
  exact D.ok 1 _ _ _ _ ha hb (fun c => (level_close he (h c.1).score).trans hw)
    (fun c hv hu => ((h c.1).output_close c.2 hv hu).trans hh)

end Katznelson.Switches
end
