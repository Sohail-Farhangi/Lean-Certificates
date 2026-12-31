module

public import PCoeff.SeaBottom
public import PCoeff.SeaUnderPeel

/-! # The isolated bottom obstruction -/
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

theorem remove (hp : p.Valid) (h : Path (After p.bottom) i U j)
    (hb : below p z a U)
    (ha : admits p z i l (U++V) (-a-R p z i)) :
    admits p z j l V (-a-R p z j) := by
  induction h with
  | stop => exact ha
  | @step i m j U hn _ ih =>
    have he : 0 ≤ -a-R p z i-z i := by
      have hh := hb i List.mem_cons_self
      rw [post] at hh
      linarith
    have hh := pop hp hn he (U:=U++V) ha
    rw [show -a-R p z i-z i = -a-R p z m by
      have hw : R p z m = R p z i + z i := hn z
      linarith] at hh
    exact ih (fun _ ht ↦ hb _ (List.mem_cons_of_mem _ ht)) hh

theorem isolated (hp : p.Valid) (hs : Solitary p)
    (h : Path (After p.bottom) i U j) (he : After p.bottom j o)
    (hv : Path (After p.bottom) o V l)
    (ha : below p z a U) (hb : below p z a V) (hc : post p z j < a) :
    ¬ admits p z i l (U++j::V) (-a-R p z i) := by
  intro hm
  have ht := remove hp h ha hm
  rw [post] at hc
  exact block hp hs he (by linarith : -a-R p z j-z j < 0)
    (peel hp (.step he (.stop o)) hv hb ht)

theorem clear (h : Path (After p.bottom) i U j) (hb : below p z a U) :
    admits p z i j U (-a-R p z i) := by
  refine ⟨U,?_,rfl⟩
  induction h with
  | stop => exact .stay _ _
  | @step i m j U hn _ ih =>
    have hh := hb i List.mem_cons_self
    rw [post] at hh
    refine .step (j:=m) (.inl ⟨by linarith,hn⟩) ?_
    rw [show -a-R p z i-z i = -a-R p z m by
      have hw : R p z m = R p z i + z i := hn z
      linarith]
    exact ih (fun _ ht ↦ hb _ (List.mem_cons_of_mem _ ht))


end Under

end Sea
end Riding
end Defect
end PMix.Fixed
