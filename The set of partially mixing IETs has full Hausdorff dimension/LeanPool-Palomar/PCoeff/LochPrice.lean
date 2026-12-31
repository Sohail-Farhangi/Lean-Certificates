module

public import PCoeff.LochRead

/-! # The obstruction to a better box estimate -/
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

namespace Moor
variable {G : Set (Joint k)} {Y V₀ : Space k} {S : Finset (Fin k)} {K : ℝ}

namespace Loch
variable {I F Z H₀ : Finset (Fin k)} {b₀ B₀ : ℝ}


structure Price (p : Rows (Fin k)) (w : Fin k) (G : Set (Joint k))
    (X Q : Space k) (R b K u : ℝ) : Prop where
  rate : 0 < R
  start : Billed p w G X (depth R Q) ∅ b
  cost : 0 ≤ b
  pos : ∀ m, 0 < Q m
  cut : 1 ≤ K
  small : 0 < u
  unit : u ≤ 1
  high : ∀ {a : ℝ}, Paid p w G X (depth R Q) (b*a) → u < K*a

structure Anchor (p : Rows (Fin k)) (w : Fin k) (G : Set (Joint k))
    (X Q : Space k) (R b u : ℝ) (S : Finset (Fin k)) : Prop where
  core : Billed p w G X (depth R Q) S (b*u)
  cross : ∀ {F : Finset (Fin k)} {a : ℝ}, 0 < a → Looks p w G R F a →
    ¬ Disjoint F S → Paid p w G X (depth R Q) (b*a)

namespace Price
variable (h : Price p w G X Q R b K u)
include h

theorem one (ha : 0 < a) (he : Looks p w G R F a) (hi : i ∈ F)
    (hh : 1 ≤ Q i) : Paid p w G X (depth R Q) (b*a) :=
  (reduce_sum (by simpa using h.start : Billed p w G X (depth R Q) ∅ (b*1)) h.cost
    h.rate ha he hi (by simp) (h.pos i) hh).finish

theorem bound (hd : Billed p w G X (depth R Q) S (b*u))
    (ha : 0 < a) (he : Looks p w G R F a) (hi : i ∈ F) (hs : Disjoint F S) :
    Q i < K*a := by
  have hp := use_sum hd h.rate ha he hi hs
  rw [mul_assoc] at hp
  have ht := h.high hp.finish
  rw [mul_comm K, mul_assoc u,div_mul_eq_mul_div] at ht
  have hi' := h.pos i
  have hh := (lt_div_iff₀ hi').mp ((lt_mul_iff_one_lt_right h.small).mp ht)
  rwa [one_mul,mul_comm a] at hh

end Price

end Loch


end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
