module

public import PCoeff.PlumeGather
public import PCoeff.CoveTwo
public import PCoeff.GroupingSeparation

/-! # Normalizing a positive word to have a unit coefficient -/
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

open Dock Return PMix.Marker Radial
variable {R : ℝ} {E J : List (Arrow (Fin k))} {H : Block p E J 1}



namespace Basin
open Cavity Plume
variable {D : ProbeSpace k} {P : Module.End ℝ (Space k)} {Q : Space k}


def read (W : List (Fin k)) : ProbeSpace k := (W.map LinearMap.proj).sum

theorem read_apply (W : List (Fin k)) (z : Space k) : read W z = spanLen W z := by
  induction W with
  | nil => simp [read,spanLen]
  | cons a W ih => simpa [read,spanLen] using congrArg (z a + ·) ih

theorem leading (W : List (Fin k)) (o : Fin k) : 1 ≤ read (o::W) (Pi.single o 1) := by
  have hh := Shape.span0 W (x:=Pi.single o 1)
    (fun i ↦ by by_cases he : i = o <;> simp [he])
  simpa [spanLen,read_apply] using hh

def probe (W : List (Fin k)) (o : Fin k) : ProbeSpace k :=
  (read (o::W) (Pi.single o 1))⁻¹ • read (o::W)

theorem probe_one (W : List (Fin k)) (o : Fin k) : probe W o (Pi.single o 1) = 1 :=
  inv_mul_cancel₀ (zero_lt_one.trans_le (leading W o)).ne'

theorem probe_le (W : List (Fin k)) (o : Fin k) (z : Space k) :
    |probe W o z| ≤ |spanLen (o::W) z| := by
  rw [probe,LinearMap.smul_apply,smul_eq_mul,abs_mul,abs_inv,
    abs_of_pos (zero_lt_one.trans_le (leading W o)),read_apply (o::W) z]
  exact mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ (leading W o))

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
