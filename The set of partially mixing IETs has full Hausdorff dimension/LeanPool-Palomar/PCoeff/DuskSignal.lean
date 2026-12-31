module

public import PCoeff.DuskForces
public import PCoeff.GleamShrink

/-! # Separation of two visits with an arbitrary narrow block -/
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

namespace Dusk
variable {S : Finset (Fin k)} {δ D : ℝ}

structure ClearStart (p : Rows (Fin k)) (x : Fin k → ℝ) (w : Fin k) (D δ u : ℝ) : Prop where
  last : ∃ o, Ends p w o
  wide : ∀ o, o ≠ w → ∀ i, u*x o < x i
  gaps : ∀ o, o ≠ w → Uncrowded p x (u*x o)
  clear : ∀ r, Reach p r → ∀ σ i j, x ∉ Hazard.Span.alarm (diff r σ i j) p D δ

structure Pinched (X : Fin k → ℝ) (m : Fin k) (S : Finset (Fin k)) (δ u : ℝ) : Prop where
  hit : S.Nonempty
  out : m ∉ S
  small : ∀ i ∈ S, X i ≤ u * X m
  apart : ∀ i ∉ S, k * (u * X m) ≤ δ * X i

theorem separated (h : Walk p l q) (hp : p.Valid) (ho : (interior (cone p)).Nonempty)
    (hw : Widths l x X) (hl : l ≠ []) (hd : 0 ≤ δ) (hu : 0 ≤ u)
    (hs : ClearStart p x w D δ u) (ht : Pinched X m S δ u)
    (hi : Initial l m) : D < Speed.length l := by
  obtain ⟨_,he⟩ := hs.last
  obtain ⟨o,ho',hm⟩ := must_shrink h hw he hi hl
  have hb : u * X m ≤ u * x o := mul_le_mul_of_nonneg_left hm hu
  have hx : Uncrowded p x (u*X m) := fun i j hv ↦
    (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)).trans_lt (hs.gaps o ho' i j hv)
  have h₀ : 0 ≤ u * X m := mul_nonneg hu ((h.width_iff.mp hw).1 m).le
  by_contra! hr
  obtain ⟨i,hij⟩ := ht.hit
  obtain ⟨r,hh,σ,j,n,hn⟩ := forces h hp ho he hx hw hr h₀ hd hij
    (hb.trans_lt (hs.wide o ho' i)) ht.out ht.small ht.apart
  exact hs.clear r hh σ j n hn

end Dusk

end Strand

end Hinge

end Prism
end PMix.Fixed
