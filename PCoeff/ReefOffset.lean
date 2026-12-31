module

public import PCoeff.QuayCharge

/-! # Two terminal probes with no overlap at the terminal pivots -/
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

namespace Price
variable (h : Price p w G X Q R b K u)
include h


theorem combine (hi : Q i = 1) (hj : Q j = 1) (hne : j ≠ i)
    (ha : 0 < a) (hb : 0 < c) (h₁ : Ready p w G i ∅ (R*a))
    (h₂ : Ready p w G j {i} (R*c))
    (hl : Looks p w G R I u) (hn : n ∈ I) (hi' : i ∉ I) (hj' : j ∉ I) :
    Billed p w G X (depth R Q) (insert n {j,i}) (b*a*c*(u/Q n)) := by
  have h₃ := h.start.take (by simp) h₁ h.rate ha
  simp only [hi,div_one,Finset.insert_empty] at h₃
  have h₄ := h₃.take (by simpa using hne) h₂ h.rate hb
  simp only [hj,div_one] at h₄
  exact use_sum h₄ h.rate h.small hl hn (by simp [hi',hj'])

theorem both (hi : Q i = 1) (hj : Q j = 1) (hne : j ≠ i)
    (ha : 0 < a) (h₁ : Ready p w G i ∅ (R*a))
    (h₂ : Ready p w G j {i} (R*Q n))
    (hl : Looks p w G R I u) (hn : n ∈ I) (hi' : i ∉ I) (hj' : j ∉ I) :
    1 ≤ K*a := by
  have he := h.combine hi hj hne ha (h.pos n) h₁ h₂ hl hn hi' hj'
  have hc : b*a*Q n*(u/Q n) = b*(u*a) := by
    have := (h.pos n).ne'
    field_simp
  rw [hc] at he
  have hh := h.high he.finish
  rw [mul_left_comm] at hh
  exact ((lt_mul_iff_one_lt_right h.small).mp hh).le

theorem offset (hi : Q i = 1) (hj : Q j = 1) (hne : j ≠ i)
    (hc : 0 < c) (h₁ : Ready p w G i ∅ (R*Q m)) (h₂ : Ready p w G j {i} (R*c))
    (hl : Looks p w G R I u) (hn : n ∈ I) (hi' : i ∉ I) (hj' : j ∉ I)
    (hz : Looks p w G R Z (Q n)) (hm : m ∈ Z) (hz₁ : i ∉ Z) (hz₂ : j ∉ Z) (hz₃ : n ∉ Z) :
    1 ≤ K*c := by
  have he := h.combine hi hj hne (h.pos m) hc h₁ h₂ hl hn hi' hj'
  have hg := use_sum he h.rate (h.pos n) hz hm (by simp [hz₁,hz₂,hz₃])
  have ht : b*Q m*c*(u/Q n)*(Q n/Q m) = b*(u*c) := by
    have := (h.pos n).ne'
    have := (h.pos m).ne'
    field_simp
  rw [ht] at hg
  have hh := h.high hg.finish
  rw [mul_left_comm] at hh
  exact ((lt_mul_iff_one_lt_right h.small).mp hh).le
end Price


end Loch


end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
