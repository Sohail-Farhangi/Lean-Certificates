module

public import PCoeff.SeaGap
public import PCoeff.MirrorStart

/-! # Removing initial and terminal bottom edges -/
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

namespace Under

theorem pop (hp : p.Valid) (ha : After p.bottom i j) (hs : 0 ≤ r-z i)
    (hr : admits p z i l (i::U) r) :
    admits p z j l U (r-z i) := by
  obtain ⟨V,hV,he⟩ := hr
  cases hV with
  | stay =>
    have hh := (perm_of he).length_eq
    simp at hh
  | @step i m j' r V hn h =>
    have hn' := (hn.resolve_right (fun h ↦ h.1.not_ge hs)).2
    have hj := same_next (Shape.valid_turn hp) hn' ha
    subst m
    rw [cons_vector i V,cons_vector i U] at he
    exact ⟨V,h,add_left_cancel he⟩

theorem trim (hp : p.Valid) (_h : Path (After p.bottom) i U j) (ha : After p.bottom j l)
    (hs : 0 ≤ r - spanLen (U++[j]) z) (hr : admits p z i l (U++[j]) r) :
    admits p z i j U r := by
  obtain ⟨V,hV,he⟩ := hr
  have hv := perm_of he
  obtain ⟨B,m,rfl,hB,hn⟩ := final_step hV (fun h' ↦ by
    have hg := hv.length_eq
    simp [h'] at hg)
  have ht : 0 ≤ r - spanLen B z - z m := by
    have hh : spanLen (B++[m]) z = spanLen (U++[j]) z := by
      rw [span_vector,span_vector,he]
    rw [← hh,spanLen_append] at hs
    simpa [spanLen,sub_sub] using hs
  have hn' := (hn.resolve_right (fun h ↦ h.1.not_ge ht)).2
  have hj := same_prev (Shape.valid_turn hp) hn' ha
  subst m
  rw [append_vector,append_vector] at he
  exact ⟨B,hB,add_right_cancel he⟩


end Under

end Sea
end Riding
end Defect
end PMix.Fixed
