module
public import Katznelson.SwitchLine

/-! An earlier large band erases even the unweighted high input, making the vertical invariance exact. -/
@[expose] public section
noncomputable section
namespace Katznelson.Switches
open Finset Palette Probes Spin FiniteRotation
open scoped Real ComplexConjugate

variable {B : ℕ} {f g : Line B} {b : Fin B} {ε η : ℝ} {t m : ℕ}

theorem Push.hide (h : Push b m ε f g) (hp : ∃ i < b, 2 ≤ scores f i) (j : Fin B) :
    level (scores g) j = level (scores f) j ∧ output g j = output f j := by
  rcases lt_or_ge j b with hj|hj
  · have hl := level_same (b:=j) (f:=scores g) (g:=scores f) (fun i hi =>
      (h.same i (hi.trans_lt hj).ne).1)
    exact ⟨hl,by simp only [output,hl,(h.same j hj.ne).2]⟩
  obtain ⟨i,hi,he⟩ := hp
  have hg : 2 ≤ scores g i := by rwa [(h.same _ hi.ne).1]
  simp [output,blocked (hi.trans_le hj) he,blocked (hi.trans_le hj) hg]

theorem Slide.output_close (h : Slide t ε η f g) (i : Fin B)
    (hf : 0 < level (scores f) i) (hg : 0 < level (scores g) i) :
    dist (output g i) (twist t 1 * output f i) ≤ η := by
  simp only [output,ite_eq_left hf,ite_eq_left hg]
  exact h.high i (level_pos hf) (level_pos hg)

theorem Slide.close (h : Slide t ε η f g) (he : 0 ≤ ε) (b : Fin B) :
    dist (port g b) (port f b) ≤ max (π/2 * ε) η := by
  rw [port,port,Prod.dist_eq]
  exact max_le_max (angle_close he h.score) (h.phase b)

end Katznelson.Switches
end
