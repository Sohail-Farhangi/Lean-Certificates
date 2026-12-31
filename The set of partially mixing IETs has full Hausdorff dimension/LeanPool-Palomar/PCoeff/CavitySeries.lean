module

public import PCoeff.CavityRadius

/-! # The double alphabet still has summable cost -/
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

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

namespace Cavity
variable {f g : Fin k → ℕ} {N₀ : ℕ}


abbrev Tags (k n : ℕ) := Labels k n × Labels k n

def cost (k n : ℕ) := (Fintype.card (Tags k n) : ℝ) * ((256:ℝ)^k*(1/2:ℝ)^n)

theorem converges (k : ℕ) : Summable (cost k) := by
  have hh := summable_pow_mul_geometric_of_norm_lt_one (k+k)
    (show ‖(1/2:ℝ)‖ < 1 by norm_num)
  have ht := hh.comp_injective Nat.succ_injective
  refine (ht.mul_left (2*((k:ℝ)+1)^(k+k)*256^k)).congr ?_
  intro n
  simp only [Function.comp_apply,Nat.cast_succ,cost,Tags,Labels,Fintype.card_prod,
    Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_mul,mul_pow,pow_succ,pow_add]
  ring

end Cavity

end Strand

end Hinge

end Prism
end PMix.Fixed
