module

public import PCoeff.SeaCrest
public import PCoeff.SeaLow

/-! # Backward deletion on a wrapping path -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed







namespace Defect
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
variable {X : Type*} [MeasurableSpace X] [MeasurableEq X] {μ : Measure X} [IsFiniteMeasure μ]
  {W : Axes μ} {k : ℕ} {p : Rows (Fin k)} {x z : Fin k → ℝ} {i j : Fin k}
  {d K M s t a b u v y : ℝ} {P : ℝ → ℝ → X}

open PMix.Fixed.Order
variable {m : Marks p} {g e : ℝ}

open scoped Matrix
variable {f : Fin k → ℝ} {hm : Measurable (Function.uncurry P)}
  {Z : Floor W p x z d P} {q : X} {r : ℝ} {w : List (Fin k)}


variable {r₀ : Rows (Fin k)} {e₀ : Arrow (Fin k)} {A : Set X} {G F : Set ℝ}
  {a₀ b₀ z₀ : Fin k → ℝ} {j₀ i₀ : Fin k} {s₀ : ℝ}

namespace Riding

open Prism.Hinge.Strand PMix.Sectors
variable {H : Motion X} {B C : List (Fin k)} {o : Fin k}

open Prism.Hinge
variable {c : ℝ} {U V : List (Fin k)}

open Absolute.Frame PMix.Window
variable {n m₁ : Fin k}

namespace Sea
variable {D E : Set ℝ} {A : ℝ}

open Ports Prism Prism.Hinge.Strand.Cord
variable {l h : Fin k} {B₁ B₂ : List (Fin k)}

namespace Crest

theorem trim (hp : p.Valid) (ha : edge p j l) (hv₀ : avoids p (U++[j]))
    (hs : r - spanLen (U++[j]) z < 0) (hr : admits p z i l (U++[j]) r) :
    admits p z i j U r := by
  obtain ⟨V,hV,he⟩ := hr
  have hv := perm_of he
  obtain ⟨B,m,rfl,hB,hn⟩ := final_step hV (fun h' ↦ by
    have hg := hv.length_eq
    simp [h'] at hg)
  have hm := hv.mem_iff.mp (show m ∈ B++[m] by simp)
  have ht : r - spanLen B z - z m < 0 := by
    have hh : spanLen (B++[m]) z = spanLen (U++[j]) z := by
      rw [span_vector,span_vector,he]
    rw [← hh,spanLen_append] at hs
    simpa [spanLen,sub_sub] using hs
  have hn' : edge p m l := (hn.resolve_left fun h ↦ ht.not_ge h.1).2
  have hj := endpt hp hn' ha (hv₀ m hm) (hv₀ j (by simp))
  subst m
  rw [append_vector,append_vector] at he
  exact ⟨B,hB,add_right_cancel he⟩


theorem peel (hp : p.Valid) (hv : Path (edge p) j V l) (ha : avoids p (U++V))
    (hb : low z (r-spanLen U z) V) (hm : admits p z i l (U++V) r) :
    admits p z i j U r := by
  induction hv generalizing U with
  | stop => simpa using hm
  | @step j o l V hn _ ih =>
    have ht : r-spanLen (U++[j]) z = r-spanLen U z-z j := by
      rw [spanLen_append,show spanLen [j] z = z j by simp [spanLen],sub_sub]
    apply trim hp hn _ (ht ▸ sub_neg.mpr hb.head)
    · exact ih (by simpa using ha) (ht.symm ▸ hb.tail) (by simpa using hm)
    intro m hm'
    apply ha
    simp at hm' ⊢
    tauto

end Crest

end Sea
end Riding
end Defect
end PMix.Fixed
