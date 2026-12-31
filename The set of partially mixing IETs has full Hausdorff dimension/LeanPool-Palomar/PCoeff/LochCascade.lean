module

public import PCoeff.MoorCouple

/-! # Propagation of a lower scale through predecessors -/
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


def Cascade (I : Finset (Fin k)) (Q : Space k) (K u : ℝ) :=
  ∀ S ⊆ I, S.Nonempty → ∃ m ∈ S, u ≤ K*Q m ∨ ∃ n ∉ S, Q n ≤ K*Q m

theorem Cascade.fill (h : Cascade I Q K u) (hK : 1 ≤ K) (hq : ∀ m, 0 < Q m)
    (hI : S ⊆ I) (hOut : ∀ n ∉ S, u ≤ a*Q n) (ha : 1 ≤ a) (m : Fin k) :
    u ≤ K^S.card * a * Q m := by
  have hK' := zero_le_one.trans hK
  have ha' := zero_le_one.trans ha
  induction S using Finset.strongInductionOn generalizing a with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with he|he
    · subst S
      simpa using hOut m (by simp)
    obtain ⟨l,hl,ht⟩ := h S hI he
    have hl' : u ≤ K*a*Q l := by
      rw [mul_comm K,mul_assoc]
      rcases ht with ht|⟨n,hn,ht⟩
      · exact ht.trans (le_mul_of_one_le_left (mul_nonneg hK' (hq l).le) ha)
      exact (hOut n hn).trans (mul_le_mul_of_nonneg_left ht ha')
    have hb (n) (hn : n ∉ S.erase l) : u ≤ K*a*Q n := by
      by_cases hh : n = l
      · rwa [hh]
      have hn' : n ∉ S := fun hc ↦ hn (Finset.mem_erase.mpr ⟨hh,hc⟩)
      rw [mul_assoc]
      exact (hOut n hn').trans (le_mul_of_one_le_left (mul_nonneg ha' (hq n).le) hK)
    have hh := ih (S.erase l) (Finset.erase_ssubset hl)
      ((Finset.erase_subset _ _).trans hI) hb (one_le_mul_of_one_le_of_one_le hK ha) (mul_nonneg hK' ha')
    rwa [← mul_assoc,← pow_succ,Finset.card_erase_add_one hl] at hh

end Loch


end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
