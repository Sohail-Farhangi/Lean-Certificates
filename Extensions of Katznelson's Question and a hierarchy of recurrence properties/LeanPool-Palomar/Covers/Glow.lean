module
public import Covers.Specs
public import Covers.Cap

/-! Continuous cutoff for the high signal, in terms of the maximum status. -/
@[expose] public section
noncomputable section
namespace Katznelson.Gears
open Finset Palette Probes Spin FiniteRotation Switches Iris
open scoped Real Quaternion

variable {I : Type} [Fintype I] {B : I → ℕ} {f g : Board B}

def strength (f : Board B) (c : Option (Cell B)) : ℝ :=
  c.elim 0 (fun i => scores (f i.1) i.2)

def height (f : Board B) := univ.sup' univ_nonempty (strength f)
def glow (f : Board B) := clip (4 * height f - 7)

theorem height_shift {ε : ℝ} (hp : 0 ≤ ε) (h : ∀ i j, scores (f i) j - scores (g i) j ≤ ε) :
    height f - height g ≤ ε := by
  rw [sub_le_iff_le_add']
  apply sup'_le
  intro c hc
  refine le_trans ?_ (add_le_add_left (le_sup' (strength g) hc) ε)
  rw [← sub_le_iff_le_add']
  cases c with
  | none => simpa [strength] using hp
  | some i => exact h _ _

theorem glow_diff {ε : ℝ} (hp : 0 ≤ ε) (h : ∀ i j, |scores (f i) j - scores (g i) j| ≤ ε) :
    |glow f - glow g| ≤ 4*ε := by
  apply clip_close
  have h1 := height_shift hp (fun i j => (abs_sub_le_iff.mp (h i j)).1)
  have h2 := height_shift hp (fun i j => (abs_sub_le_iff.mp (h i j)).2)
  rw [abs_le]; constructor <;> linarith

theorem glow_peak (h : glow f ≠ 0) : Peaked (brightness f) := by
  apply Switches.peak
  by_contra! hn
  have hh : height f ≤ 3/2 := by
    apply sup'_le
    rintro (_|i) _
    · change (0:ℝ) ≤ 3/2; norm_num
    exact (hn i.1 i.2).le
  exact h (clip_zero (by linarith))

theorem glow_on (h : light f = false) : glow f = 1 := by
  have he : ¬Switches.Bad f := fun hu => by rw [(light_iff _).mpr hu] at h; contradiction
  simp only [Switches.Bad] at he
  push Not at he
  obtain ⟨i,j,hj⟩ := he
  have hh : 2 ≤ height f :=
    hj.trans (le_sup' (strength f) (mem_univ (some (⟨i,j⟩ : Cell B))))
  exact clip_one (by linarith)

end Katznelson.Gears
end
