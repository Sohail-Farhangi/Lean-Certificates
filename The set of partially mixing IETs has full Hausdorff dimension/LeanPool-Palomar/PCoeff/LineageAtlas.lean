module

public import PCoeff.LineageFactors
public import PCoeff.SpotDiagonal
public import PCoeff.ClockBoth

/-! # Finite alphabets of nonempty return bundles over an arbitrary channel -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Lineage

open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy PMix.SectionMap Matrix
open PMix.Fixed.Peak PMix.Fixed.Clock PMix.Fixed.Radial.Plant PMix.Fixed.Return
open scoped Matrix
variable {n : ℕ}


def flatten {α : Type} (W : ℕ → Bundle α) :=
  letters (fun i ↦ (W i).site) (fun _ ↦ ())

theorem writes {α : Type} (W : ℕ → Bundle α) : Writes W (flatten W) := by
  intro n
  let D := fun i ↦ (W i).site
  let x : Fixed.Radial.Site.Choices D := fun _ ↦ ()
  change chain D x n = word (letters D x) (chain D x n).length
  rw [← chain_eq,List.length_ofFn,begin_eq]

structure Atlas (n : ℕ) where
  order : Equiv.Perm (Fin (n+2))
  ch : Channeled order
  init : Fixed.Clock.Origin ch.row
  m : ℕ
  label : Fin m → Bundle (Gaps ch.row ch.L ch.R)

namespace Atlas
variable (U : Atlas n)

def docket : Docket n := ⟨U.ch.row,U.ch.standard,U.init⟩
def pulse (i : Fin U.m) := spell (U.label i).word
def mat (i : Fin U.m) := product ℝ (U.pulse i)
def path (w : List (Fin U.m)) := w.flatMap U.pulse
def initial := product ℝ U.init.path
def initialHeight := (1 : Row (n+2)) ᵥ* U.initial
def route (ω : ℕ → Fin U.m) (b : ℕ) := U.init.path ++ U.path (word ω b)
end Atlas

end PMix.Lineage
