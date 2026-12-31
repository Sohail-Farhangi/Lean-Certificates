module

public import PCoeff.GleamTorch
public import PCoeff.HazardNegligible
public import PCoeff.StrandRewind

/-! # Detecting an alarm at the last victory of the narrow label -/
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

open Dock Return PMix.Marker
variable {δ : ℝ} {Y₀ : ℝ → Set (Joint k)}


theorem last_victory (h : Walk p l q) (hw : Widths l x X) (hd : 0 ≤ d)
    (hr : Speed.length l ≤ R) (hs : X j < x j)
    (hb : ∀ m, m ≠ j → X j ≤ d * X m) :
    x ∈ Hazard.alarm p R d := by
  induction l using List.reverseRecOn generalizing q X with
  | nil => exact (hs.ne (congrFun hw.2.symm j)).elim
  | append_singleton l e ih =>
    obtain ⟨r,h₀,h₁⟩ := reverse_split h
    cases h₁ with
    | cons he hv =>
      cases hv
      by_cases hj : e.winner = j
      · obtain ⟨hX,hx⟩ := h.width_iff.mp hw
        refine ⟨l,e,⟨_,h⟩,hr,⟨X,hX,hx.symm⟩,?_⟩
        rw [hx,cancel' h,hj]
        exact hb _ (hj ▸ he.1.symm)
      have hr' := (Speed.length_mono l [e]).trans hr
      have hh := e.mul_other X (Ne.symm hj)
      have ha : Widths [e] (e.matrix ℝ *ᵥ X) X :=
        ⟨X,he.width_iff.mpr ⟨(h.width_iff.mp hw).1,rfl⟩,(h.width_iff.mp hw).1,rfl⟩
      refine ih h₀ (front h₀ he hw) hr' (hh.trans_lt hs) (fun m hm' ↦ ?_)
      rw [hh]
      exact (hb m hm').trans (mul_le_mul_of_nonneg_left (Edge.width_mono ha m) hd)

end Strand

end Hinge

end Prism
end PMix.Fixed
