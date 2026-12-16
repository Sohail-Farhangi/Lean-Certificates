module
public import Katznelson.SwitchRamp

/-! The height of the earlier bands, with the value zero for an empty prefix. -/
@[expose] public section
noncomputable section
namespace Katznelson.Switches
open Finset Palette Probes Spin FiniteRotation
open scoped Real ComplexConjugate

variable {B : ℕ} {f g : Fin B → ℝ} {b : Fin B} {ε : ℝ}

def crest (f : Fin B → ℝ) (b : Fin B) :=
  univ.sup' ⟨b,mem_univ _⟩ (fun i => if i<b then f i else 0)

theorem under {i : Fin B} (hi : i < b) : f i ≤ crest f b := by
  simpa only [crest,ite_eq_left hi] using
    le_sup' (s:=univ) (fun j => if j<b then f j else 0) (mem_univ i)

theorem crest_le {z : ℝ} (hz : 0 ≤ z) (h : ∀ i < b, f i ≤ z) : crest f b ≤ z := by
  apply sup'_le
  intro i _
  split
  · exact h _ ‹_›
  exact hz

theorem crest_pos (f : Fin B → ℝ) (b : Fin B) : 0 ≤ crest f b := by
  simpa [crest] using le_sup' (s:=univ) (fun j => if j<b then f j else 0) (mem_univ b)

theorem crest_shift (he : 0 ≤ ε) (h : ∀ i < b, f i - g i ≤ ε) :
    crest f b - crest g b ≤ ε := by
  rw [sub_le_iff_le_add]
  exact crest_le (add_nonneg he (crest_pos _ _)) fun i hi =>
    (sub_le_iff_le_add.mp (h i hi)).trans (add_le_add_right (under hi) _)

theorem crest_close (he : 0 ≤ ε) (h : ∀ i, |f i - g i| ≤ ε) :
    |crest f b - crest g b| ≤ ε := by
  exact abs_sub_le_iff.mpr ⟨crest_shift he (fun i _ => (abs_sub_le_iff.mp (h i)).1),
    crest_shift he (fun i _ => (abs_sub_le_iff.mp (h i)).2)⟩

theorem crest_same (h : ∀ i < b, f i = g i) : crest f b = crest g b := by
  apply le_antisymm
  · exact crest_le (crest_pos _ _) fun i hi => (h i hi).le.trans (under hi)
  exact crest_le (crest_pos _ _) fun i hi => (h i hi).ge.trans (under hi)

end Katznelson.Switches
end
