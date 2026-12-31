module

public import PCoeff.MeshSettle

/-! # Noncollapse of the height at a limiting opening -/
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


theorem opening.sign (h : opening p i w z) (L : Fan p i j w) :
    0 ≤ z i ∧ - z i ≤ z w ∧ z w ≤ 0 := by
  have ht := height_nn h.1 w
  have hb := height_nn h.1 i
  rw [L.toLoop.height_w] at ht
  rw [L.height_i] at hb
  have hs := h.2.1
  rw [sum_select L.ne] at hs
  simp [select,L.apart.1.symm,L.apart.2.symm] at ht hb
  exact ⟨ht,by linarith,by linarith⟩

theorem flag_dilate (hp : A.Nodup) (hz : ∀ m, |z m| ≤ s) (hs : 0 < s) (i : Fin k) :
    |position A z i| ≤ k*s := by
  have he : A.length ≤ k := by simpa using hp.length_le_card
  have hu (m : Fin k) : |(s⁻¹ • z) m| ≤ 1 := by
    rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hs),inv_mul_le_iff₀ hs,
      mul_one]
    exact hz m
  have h := (flag_cap hu A i).trans (Nat.cast_le.mpr he)
  rw [position_smul,abs_mul,abs_of_pos (inv_pos.mpr hs),inv_mul_le_iff₀ hs,mul_comm] at h
  exact h

def collar (k : ℕ) : ℝ := 1/(2*(k:ℝ)*k+1)

theorem collar_pos (k : ℕ) : 0 < collar k := by unfold collar; positivity

theorem opening.secure (h : opening p i w z) (L : Fan p i j w) (hi : z i ≠ 0) :
    collar k * total p (select i w z) < z i := by
  obtain ⟨ha,hb,hc⟩ := h.sign L
  have hp := ha.lt_of_ne hi.symm
  have hs (m) : |select i w z m| ≤ z i := by
    rw [select]
    split
    next hm =>
      simp only [Finset.mem_insert,Finset.mem_singleton] at hm
      rcases hm with rfl | rfl
      · exact (abs_of_nonneg ha).le
      exact abs_le.mpr ⟨hb,hc.trans ha⟩
    rwa [abs_zero]
  have ht (m) : height p (select i w z) m ≤ k*z i + k*z i := by
    rw [height_eq]
    exact add_le_add ((le_abs_self _).trans (flag_dilate L.valid.1 hs hp m))
      ((neg_le_abs _).trans (flag_dilate L.valid.2.1 hs hp m))
  rw [collar,one_div,inv_mul_lt_iff₀ (by positivity),total_eq]
  apply lt_of_le_of_lt (Finset.sum_le_sum (fun m _ ↦ ht m))
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  linarith

end Strand

end Hinge

end Prism
end PMix.Fixed
