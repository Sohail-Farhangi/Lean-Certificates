module

public import PCoeff.CoveJoin
public import PCoeff.CoveCone

/-! # All upper corners on the unfolded circuit are nonnegative -/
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

namespace Cove
variable {τ ρ : ℝ} {W D₁ D₂ : List (Fin k)} {d₀ : Fin k → Fin k → Prop}


theorem full_top (hp : p.Valid) (hc : z ∈ cone p) (h₀ : 0 ≤ ∑ m, z m) :
    High z 0 0 p.top := by
  intro D E _ he
  rw [zero_add]
  have hn := hp.1
  cases E with
  | nil =>
    rw [List.append_nil] at he
    rw [← he,spanLen_full hn (fun m ↦ (hp.2.2 m).1)]
    exact h₀
  | cons m E =>
    have hh : 0 ≤ position p.top z m := hc.1 m
    rw [he] at hn hh
    rwa [suffix_position hn] at hh

namespace Rails
variable (L₀ : Rails p i j U V B)
include L₀

theorem unfolded (hc : z ∈ cone p) (h₀ : 0 ≤ ∑ m, z m)
    (hh : High z 0 (height p z j) (j::U)) :
    High z (spanLen (j::U) z) 0 (i::(V++U)) := by
  have hu := full_top L₀.valid hc h₀
  have he : spanLen p.top z = z j-height p z j := by
    rw [spanLen_full L₀.valid.1 (fun m ↦ (L₀.valid.2.2 m).1),
      ← spanLen_full L₀.valid.2.1 (fun m ↦ (L₀.valid.2.2 m).2),L₀.bot,L₀.height_bot,
      spanLen_append,show spanLen [j] z = z j by simp [spanLen]]
    ring
  have hv : High z (0+spanLen p.top z) 0 U := by
    intro D E hn h
    have ha := hh.tail D E hn h
    rw [he]
    linarith
  have hf := hu.join hv
  rw [L₀.top,List.append_assoc] at hf
  simpa using High.drop (U:=j::U) (V:=(i::V)++U) hf

end Rails

end Cove

end Sea
end Riding
end Defect
end PMix.Fixed
