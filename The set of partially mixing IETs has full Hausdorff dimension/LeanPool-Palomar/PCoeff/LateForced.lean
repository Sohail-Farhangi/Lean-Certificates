module

public import PCoeff.ByCoding
public import PCoeff.TravelRead

/-! # It suffices to exclude each forced odd block eventually -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Return
open PMix.Rauzy Pressure Matrix Finset Real
open scoped Matrix
variable {k N n m : ℕ} {r p : Rows (Fin k)} {A J l v : List (Arrow (Fin k))}

variable (C : Cut r A J)

open Radial Radial.Upper PMix.SectionMap
variable {x y z : Space k}


variable {X : Type} {W : Window (Gaps r A J) X} {ξ : ℕ → Gaps r A J}

def excludes (W : Window (Gaps r A J) X) (ξ : ℕ → Gaps r A J) :=
  ∀ j, ∀ w : Block r A J (2*j+1), W.forced j w → ∀ᶠ b in atTop, tail ξ b (2*j+1) ≠ w

theorem excludes.all (h : excludes W ξ) (w : Block r A J n) (hw : w ∉ W.allow n) :
    ∀ᶠ b in atTop, tail ξ b n ≠ w := by
  simp only [Window.allow,mem_ofPred_eq] at hw
  push Not at hw
  obtain ⟨e,j,he,hf⟩ := hw
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h j _ hf)
  filter_upwards [eventually_ge_atTop N] with b hb h'
  apply hN (b+e) (by omega)
  subst w
  funext i
  simp [tail,add_assoc]

end Return

end PMix.Fixed
