module

public import PCoeff.PortsAfter

/-! # Directed paths specified by their departing labels -/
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
open Mosaic PMix.Fixed.Prism.Hinge.Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

namespace Cord
variable {g h m n : Fin k} {D E W A₁ A₂ : List (Fin k)}
variable {d₀ d₁ : Fin k → Fin k → Prop}


inductive Path (d : Fin k → Fin k → Prop) : Fin k → List (Fin k) → Fin k → Prop
  | stop (i : Fin k) : Path d i [] i
  | step {i j m : Fin k} {U : List (Fin k)} : d i j → Path d j U m → Path d i (i :: U) m

theorem Path.join (h₁ : Path d₀ i U j) (h₂ : Path d₀ j V o) : Path d₀ i (U++V) o := by
  induction h₁ with
  | stop => exact h₂
  | step hs _ ih => exact .step hs (ih h₂)

theorem Path.change (h : Path d₀ i U j)
    (he : ∀ a ∈ U, ∀ b, d₀ a b → d₁ a b) : Path d₁ i U j := by
  induction h with
  | stop => exact .stop _
  | step hs _ ih => exact .step (he _ List.mem_cons_self _ hs) (ih fun _ ha ↦ he _ (List.mem_cons_of_mem _ ha))

theorem Path.beginAt (h : Path d₀ i U j) (hn : U ≠ []) : i ∈ U := by
  cases h with
  | stop => contradiction
  | step => exact List.mem_cons_self

def Along (p : Rows (Fin k)) (i j : Fin k) := After p.top i j ∨ After p.bottom i j

theorem Path.distance (h : Path (After A) i U j) (x : Fin k → ℝ) :
    position A x j = position A x i + spanLen U x := by
  induction h with
  | stop => simp [spanLen]
  | step hs _ ih => simp only [ih,hs x,spanLen,List.map_cons,List.sum_cons,add_assoc]

end Cord

end Strand

end Hinge

end Prism
end PMix.Fixed
