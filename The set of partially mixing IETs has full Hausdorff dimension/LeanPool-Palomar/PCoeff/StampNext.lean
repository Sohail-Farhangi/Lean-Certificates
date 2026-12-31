module

public import PCoeff.StampCarry
public import PCoeff.StampTop
public import PCoeff.StampBottom

/-! # One-step transport for the complete agreement set -/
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

namespace Stamp

open Prism.Hinge.Strand Prism.Hinge.Thread
variable {l : List (Arrow (Fin k))} {p₁ : Rows (Fin k)}


theorem subt (he : Step p e₀ r₀) (z : Fin k → ℝ) :
    Subtract e₀ (e₀.matrix ℝ *ᵥ z) z := by
  constructor
  · rw [e₀.mul_winner,e₀.mul_other _ he.1.symm,add_sub_cancel_right]
  exact fun _ h ↦ (e₀.mul_other _ h).symm

omit [MeasurableEq X] [IsFiniteMeasure μ] in
theorem Seen.next (h : Seen P A G p x (e₀.matrix ℝ *ᵥ z))
    (Z : PMix.Zip.Chart W.H P d p x (e₀.matrix ℝ *ᵥ z))
    (he : Step p e₀ r₀) (hp : p.Valid) (hw : WidthStep e₀ x a₀)
    (hd : d ≤ a₀ e₀.winner) (hk : Keep G F r₀ a₀) (hc : Copies p e₀ x a₀ s G) :
    Seen P A F r₀ a₀ z := by
  have h₁ := table (he.cuts hp hw) hw.2.2
  have h₂ := table (signed he hp z) (subt he z)
  have hr := he.valid hp
  have hx := (he.width_iff.mp hw).1
  have h₃ := fun u hu ↦ carried he hp hw hk hc (u:=u) hu
  cases ha : e₀.side
  · rw [ha,Rows.winning,Rows.losing,Rows.winning,Rows.losing] at h₁ h₂
    rw [ha,Rows.losing,Rows.losing] at h₃
    exact h.top Z ⟨h₁,h₂,he.1,hw.1 _,hx _,hd⟩ hr hx hk h₃
  rw [ha,Rows.winning,Rows.losing,Rows.winning,Rows.losing] at h₁ h₂
  rw [ha,Rows.losing,Rows.losing] at h₃
  exact h.bottom Z ⟨h₁,h₂,he.1,hw.1 _,hx _,hd⟩ hr hx hk h₃

end Stamp

end Defect

end PMix.Fixed
