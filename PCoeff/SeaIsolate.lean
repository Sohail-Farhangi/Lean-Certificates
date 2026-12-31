module

public import PCoeff.SeaClip
public import PCoeff.SeaRemove

/-! # An isolated failed crossing, even on a wrapping path -/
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

theorem block (hp : p.Valid) (hs : Solitary p) (ha : edge p i j) (hb : 0 ≤ r - z i) :
    ¬ admits p z i j [i] r := by
  rintro ⟨U,hU,he⟩
  have hu : U = [i] := by simpa using perm_of he
  subst U
  cases hU with
  | step hn hh =>
    cases hh
    exact distinct hp hs ha (hn.resolve_right (fun h ↦ h.1.not_ge hb)).2


theorem isolated (hp : p.Valid) (hs : Solitary p)
    (h : Path (edge p) i U j) (he : edge p j o)
    (hv : Path (edge p) o V l) (hd : avoids p (j::V))
    (ha : low z r U) (hb : low z (r-spanLen (U++[j]) z) V)
    (hc : spanLen (U++[j]) z ≤ r) :
    ¬ admits p z i l (U++j::V) r := by
  intro hm
  have ht := remove hp h ha hm
  rw [spanLen_append,← sub_sub] at hb
  rw [spanLen_append,show spanLen [j] z = z j by simp [spanLen]] at hc
  exact block hp hs he (by linarith : 0 ≤ r-spanLen U z-z j)
    (peel hp hv (U:=[j]) hd hb ht)

end Crest

end Sea
end Riding
end Defect
end PMix.Fixed
