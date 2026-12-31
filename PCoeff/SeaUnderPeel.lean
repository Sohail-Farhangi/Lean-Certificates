module

public import PCoeff.SeaLower

/-! # Peeling a terminal path in the lower row -/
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

def post (p : Rows (Fin k)) (z : Fin k → ℝ) (i : Fin k) := -(R p z i + z i)

def below (p : Rows (Fin k)) (z : Fin k → ℝ) (a : ℝ) (U : List (Fin k)) :=
  ∀ l ∈ U, a < post p z l

theorem peel (hp : p.Valid) (h : Path (After p.bottom) i U j)
    (hv : Path (After p.bottom) j V l) (hb : below p z a V)
    (ha : admits p z i l (U++V) (-a-R p z i)) :
    admits p z i j U (-a-R p z i) := by
  induction hv generalizing U with
  | stop => simpa using ha
  | @step j o l V hn _ ih =>
    have h' := h.join (.step hn (.stop o))
    have he : 0 ≤ -a-R p z i - spanLen (U++[j]) z := by
      have hf : R p z j = R p z i + spanLen U z := h.distance z
      have hh := hb j List.mem_cons_self
      rw [post] at hh
      rw [spanLen_append,show spanLen [j] z = z j by simp [spanLen]]
      linarith only [hh,hf]
    apply trim hp h hn he
    exact ih h' (fun _ ht ↦ hb _ (List.mem_cons_of_mem _ ht)) (by simpa using ha)


end Under

end Sea
end Riding
end Defect
end PMix.Fixed
