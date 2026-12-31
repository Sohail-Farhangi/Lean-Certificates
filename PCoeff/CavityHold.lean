module

public import PCoeff.CavityFree
public import PCoeff.CavityPins

/-! # Uniform integrable envelope for all positive auxiliary widths -/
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

theorem Shard.hold (H : Shard p i j w a u x z) (L : Fan p i j w)
    (ha : 0 < a) (hu : 0 < u) (he : x = stretch j w a u X) :
    (X,pinch i w (a/u) z) ∈ vault p i := by
  have ht (m) : x m = ratios j w a u m * X m := by rw [he,stretch_at]
  have hw : |X w| ≤ 1 := by
    have h := H.wide
    rw [ht,ratios,ite_eq_left rfl,mem_Ioc] at h
    exact abs_le.mpr ⟨by linarith,by linarith⟩

  have hj : |X j| ≤ 4 := by
    have h := H.small
    have hh := H.positive j
    rw [ht,ratios,ite_eq_right L.apart.2.symm,ite_eq_left rfl] at h hh
    rw [abs_of_pos (pos_of_mul_pos_right hh hu.le)]
    exact le_of_mul_le_mul_left (h.trans_eq (mul_comm ..)) hu
  have hi : |X i| ≤ 4 := by
    have h := H.scale
    rw [ht,ratios,ite_eq_right L.ne,ite_eq_right L.apart.1,mem_Ioc] at h
    rw [abs_of_pos (pos_of_mul_pos_right (ha.trans h.1) ha.le)]
    exact le_of_mul_le_mul_left (by linarith) ha

  obtain ⟨h₁,h₂,h₃,h₄⟩ := H.pins L ha hu
  apply Tame.cover
  refine ⟨⟨hi,h₁.trans (by norm_num),h₄.trans (by norm_num)⟩,?_⟩
  intro m
  by_cases h : m = i ∨ m = j ∨ m = w
  · left
    rcases h with rfl|rfl|rfl
    · exact ⟨hi,h₁.trans (by norm_num)⟩
    · exact ⟨hj,h₂.trans (by norm_num)⟩
    exact ⟨hw.trans (by norm_num),h₃.trans (by norm_num)⟩
  simp only [not_or] at h
  obtain ⟨hi',hj',hw'⟩ := h
  right
  have hv' : x m = a * X m := by rw [ht,ratios,ite_eq_right hw',ite_eq_right hj']
  have hm := H.positive m
  rw [hv'] at hm
  have hX := (pos_of_mul_pos_right hm ha.le).le
  have hs := div_pos ha hu
  have hh : a/u * height p z m * X m ≤ 1 := by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ hu,one_mul,
      mul_comm a,mul_assoc,← hv']
    exact H.residual L hu hi' hw'
  have hv : |pinch i w (a/u) z m| ≤ a/u * height p z m := by
    rw [pinch_at,ite_eq_right (by simp [hi',hw']),abs_mul,abs_of_pos hs]
    exact mul_le_mul_of_nonneg_left (fan_mid L H.inside hi' hw') hs.le
  have ht := flag_rescale L hi' hj' hw' H.inside hs

  have hm' (c : ℝ) (hc : c ≤ a/u * height p z m) : |X m| * c ≤ 1 := by
    rw [abs_of_nonneg hX,mul_comm]
    exact (mul_le_mul_of_nonneg_right hc hX).trans hh
  exact ⟨free L hi' hj' hw',hm' _ hv,hm' _ ht.1,hm' _ ht.2⟩

theorem shard_pre (L : Fan p i j w) (ha : 0 < a) (hu : 0 < u) :
    inflate i j w a u ⁻¹' {y | Shard p i j w a u y.1 y.2} ⊆ vault p i := by
  rintro ⟨X,v⟩ h
  change Shard p i j w a u (stretch j w a u X) (pinch i w (u/a) v) at h
  have he := h.hold L ha hu rfl
  rwa [← inv_div,pinch_inverse i w (div_pos hu ha).ne'] at he

end Cavity

end Strand

end Hinge

end Prism
end PMix.Fixed
