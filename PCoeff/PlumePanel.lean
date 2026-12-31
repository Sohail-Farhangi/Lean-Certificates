module

public import PCoeff.PlumeChart
public import PCoeff.PlumeGather

/-! # Coordinate boxes with the pivot and both row tests -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

namespace Strand
open Mosaic Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

variable {R : ℝ}

variable {S : Finset (Fin k)}

open Radial
variable {α : Type*} {F₀ : Filter α} {b₀ u₀ : α → ℝ}

namespace Plume
open Cavity
variable {D : ProbeSpace k}

variable {f g : Fin k → ℕ} {N₀ : ℕ}

namespace Plan
variable (P : Plan k)

def widths (f g : Fin k → ℕ) :=
  {x ∈ chest (radius f g) | ∀ m ∈ P.rare, |x P.pivot| ≤ radius f g m}

def levels (p : Rows (Fin k)) (t : ℝ) (f g : Fin k → ℕ) :=
  {z ∈ chest (radius g f) | |gather P.rest z| ≤ 8 ∧
    ∀ m, 0 < f m → |position p.top (P.lift t z) m| ≤ t * radius g f m ∧
      |position p.bottom (P.lift t z) m| ≤ t * radius g f m}

def panel (p : Rows (Fin k)) (t : ℝ) (f g : Fin k → ℕ) :=
  P.widths f g ×ˢ P.levels p t f g

def fits (f g : Fin k → ℕ) (n : ℕ) :=
  f P.win = 0 ∧ g P.win = 0 ∧ f P.main = 0 ∧ g P.main = 0 ∧
    (∀ m ∈ P.rare, f m = 0) ∧ (∀ m, 0 < f m → g m = 0) ∧
    (n = 0 ∨ ∃ m, k*n < max (f m) (g m))

theorem initial (p : Rows (Fin k)) (t : ℝ) (f g : Fin k → ℕ) :
    volume (P.panel p t f g) ≤ ENNReal.ofReal ((256:ℝ)^k*(1/2:ℝ)^0) := by
  rw [← smaller_volume f g P.win 0]
  apply measure_mono
  rintro a ⟨ha,hb⟩
  have he : smallerBox f g P.win 0 = radius g f := by funext m; simp [smallerBox]
  exact ⟨ha.1,he.symm ▸ hb.1⟩

end Plan

end Plume

end Strand

end Hinge

end Prism
end PMix.Fixed
