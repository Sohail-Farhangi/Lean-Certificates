module

public import PCoeff.PortsLedger

/-! # Reading the wrap count on an injective chart -/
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

omit [MeasurableEq X] [IsFiniteMeasure μ]

namespace Ports
open Prism
variable {l h : Fin k}


theorem sum_point (i : Fin k) : ∑ l, point i l = 1 := by simp [point]

theorem sum_mark (r : ℝ) (i j : Fin k) : ∑ l, mark r i l = ∑ l, mark r j l := by
  unfold mark
  split <;> simp

theorem total (z : Fin k → ℝ) (r : ℝ) (U : List (Fin k)) (i j : Fin k) :
    ∑ l, flips z r U l = (∑ l, mark r i l) - ∑ l, mark (r-spanLen U z) j l := by
  induction U generalizing r i with
  | nil => simp [flips,spanLen,sum_mark r i j]
  | cons n U ih =>
    have hz : r - spanLen (n::U) z = r-z n-spanLen U z := by simp [spanLen,sub_sub]
    simp only [flips,Pi.add_apply,Pi.sub_apply,Finset.sum_add_distrib,
      Finset.sum_sub_distrib,ih (r-z n) n,hz]
    rw [sum_mark r i n]
    ring

def logbook (z : Fin k → ℝ) (i : Fin k) (r : ℝ) (U : List (Fin k))
    (j o : Fin k) (c : ℝ) :=
  flips z r U + c • point o + mark (r-spanLen U z) j - mark r i

theorem log_total (z : Fin k → ℝ) (i : Fin k) (r : ℝ) (U : List (Fin k))
    (j o : Fin k) (c : ℝ) :
    ∑ l, logbook z i r U j o c l = c := by
  simp only [logbook,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,sum_point,
    total z r U i j]
  ring

theorem charge (hp : p.Valid) (hf : Faithful p) (ho : Terminal p.bottom o)
    (h : Sail p z i r U j)
    (he : left p i + vector U - left p j = height p f) :
    0 ≤ ∑ l, f l ∧ f = logbook z i r U j o (∑ l, f l) := by
  obtain ⟨c,hc,hh⟩ := ledger hp ho h
  have hv : f = logbook z i r U j o c := by
    apply sub_eq_zero.mp
    apply hf
    rw [minus,← he,hh]
    exact sub_self _
  rw [hv,log_total]
  exact ⟨hc,rfl⟩

end Ports

end Riding

end Defect

end PMix.Fixed
