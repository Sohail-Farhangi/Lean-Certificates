module

public import PCoeff.SeaGap
public import PCoeff.CordBottom

/-! # No escape at the lower boundary even by a wrapped edge -/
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


theorem block (hp : p.Valid) (hs : Solitary p) (ha : After p.bottom i j)
    (hb : r-z i < 0) : ¬ admits p z i j [i] r := by
  rintro ⟨U,hU,he⟩
  have hu : U = [i] := by simpa using perm_of he
  subst U
  by_cases ht : Terminal p.top i
  · obtain ⟨B,C,hc,_⟩ := List.eq_append_cons_of_mem (hp.2.2 i).2
    have H : End p i B C := ⟨hp,ht,hc⟩
    have hh : right p j = right p i + point i := step_row ha
    have hv : vector [i] = right p j - right p i := by
      rw [Traverse.Region.vector_one,hh,add_sub_cancel_left]
    have he' := Cord.bottom hs H hU hv
    cases he' with
    | step h _ _ => exact hb.not_ge h
  cases hU with
  | step hn hh =>
    cases hh
    rcases hn with h|⟨_,h|⟨h,_⟩⟩
    · exact hb.not_ge h.1
    · exact apart (hs _ (reach_self _)) h ha
    exact ht h

end Under

end Sea
end Riding
end Defect
end PMix.Fixed
