module

public import PCoeff.LochNested
public import PCoeff.MoorScale

/-! # Grading relative to the nearer of u and one -/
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

variable {N : ℕ} {L : Tags k N}


def base (S : Finset (Fin k)) (u : ℝ) : Space k :=
  fun m ↦ if m ∈ S then u else 1

def near (u : ℝ) (Q : Space k) : Finset (Fin k) :=
  Finset.univ.filter (fun m ↦ Q m * Q m ≤ u)

def scaled (S : Finset (Fin k)) (u : ℝ) (Q : Space k) :=
  fun m ↦ Q m / base S u m

theorem base_pos (hu : 0 < u) (S : Finset (Fin k)) (m : Fin k) :
    0 < base S u m := by unfold base; split <;> positivity

theorem scaled_pos (hu : 0 < u) (hq : ∀ m, 0 < Q m) (S : Finset (Fin k)) (m : Fin k) :
    0 < scaled S u Q m := div_pos (hq _) (base_pos hu _ _)

theorem Range.relative (h : Range Q K u) (hK : 1 ≤ K) (hu : 0 < u) (_hu' : u ≤ 1)
    (hq : ∀ m, 0 < Q m) (m : Fin k) :
    scaled (near u Q) u Q m ≤ K ∧ (scaled (near u Q) u Q m)⁻¹ ≤ K^k := by
  have h₀ := zero_le_one.trans hK
  have hh := h.low m
  have he := h.either m
  have ha := hq m
  have hk : 1 ≤ k := Nat.zero_lt_of_lt m.isLt
  have h' : K ≤ K^k := le_self_pow₀ hK (by omega)
  simp only [scaled,base,near,Finset.mem_filter,Finset.mem_univ,true_and]
  split
  next hc =>
    rw [div_le_iff₀ hu,inv_div,div_le_iff₀ ha]
    refine ⟨?_,hh⟩
    rcases he with he|hl
    · exact he
    linarith only [mul_le_mul_of_nonneg_left hc h₀,mul_le_mul_of_nonneg_right hl ha.le]
  next hc =>
    rw [div_one,← one_div,div_le_iff₀ ha]
    refine ⟨h.high m,?_⟩
    have hl : 1 ≤ K*Q m := by
      rcases he with he|he
      · apply le_of_mul_le_mul_right _ ha
        linarith only [he,mul_le_mul_of_nonneg_left (le_of_not_ge hc) h₀]
      exact he
    exact hl.trans (mul_le_mul_of_nonneg_right h' ha.le)

end Loch


end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
