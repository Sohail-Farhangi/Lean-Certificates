module

public import PCoeff.MoorCouple

/-! # Replacing a coordinate by a sum and bounding the new cost -/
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


def Looks (p : Rows (Fin k)) (w : Fin k) (G : Set (Joint k)) (R : ℝ)
    (F : Finset (Fin k)) (a : ℝ) := restricts p w G (gather F) (R*a)

theorem Looks.ready (h : Looks p w G R F a)
    (hi : i ∈ F) (hs : Disjoint F S) : Ready p w G i S (R*a) := by
  refine ⟨gather F,by simp [gather_single,hi],?_,h⟩
  intro v z he
  rw [gather_at,gather_at]
  exact Finset.sum_congr rfl fun m hm ↦ he m (Finset.disjoint_left.mp hs hm)

theorem widen (h : Billed p w G X V₀ S a) (hh : a ≤ b) : Billed p w G X V₀ S b := by
  obtain ⟨Y,hy,ho,hf,hb⟩ := h
  exact ⟨Y,hy,ho,hf,hb.trans hh⟩

theorem use_sum (h : Billed p w G X (depth R Q) S b)
    (hR : 0 < R) (ha : 0 < a) (he : Looks p w G R F a) (hi : i ∈ F) (hs : Disjoint F S) :
    Billed p w G X (depth R Q) (insert i S) (b * (a / Q i)) :=
  h.take (Finset.disjoint_left.mp hs hi) (he.ready hi hs) hR ha

theorem reduce_sum (h : Billed p w G X (depth R Q) S (b*c))
    (hb : 0 ≤ b) (hR : 0 < R) (ha : 0 < a)
    (he : Looks p w G R F a) (hi : i ∈ F) (hs : Disjoint F S)
    (hq : 0 < Q i) (hc : c ≤ Q i) :
    Billed p w G X (depth R Q) (insert i S) (b*a) := by
  apply widen (use_sum h hR ha he hi hs)
  rw [← mul_div_assoc,div_le_iff₀ hq]
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc hb) ha.le]

end Loch


end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
