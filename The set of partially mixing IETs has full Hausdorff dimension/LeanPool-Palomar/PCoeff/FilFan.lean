module

public import PCoeff.FilAbove
public import PCoeff.FilExact

/-! # Vanishing of the exact correction for a fan with one narrow letter -/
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


theorem PairFan.back (L : PairFan q i j w) (h : Step p e q)
    (hp : p.Valid) :
    e.winner ≠ j ∧ PairFan p i j w ∨ e.winner = j ∧ ¬ faced e i w := by
  cases hs : e.side
  · exact L.above_alt h hp hs
  exact Or.inl (L.below h hs)

theorem PairFan.backwards (L : PairFan q i j w) (h : Walk p l q)
    (hp : p.Valid) (hh : ∀ f ∈ l, f.winner ≠ j) :
    PairFan p i j w := by
  induction h with
  | nil => exact L
  | @cons p r q e l he h ih =>
    have hr := ih L (he.valid hp) (fun f hf ↦ hh f (List.mem_cons_of_mem _ hf))
    exact ((hr.back he hp).resolve_right (fun hn ↦ hh e List.mem_cons_self hn.1)).2

theorem PairFan.no_bill (L : PairFan q i j w) (h : Walk p l q) (hp : p.Valid) :
    ¬ billed l i j w := by
  rintro ⟨M,e,N,rfl,he,hn,hh⟩
  obtain ⟨r,hr,ht⟩ := reverse_split h
  cases ht with
  | cons ha hb =>
    have hu := hr.valid hp
    have hm := L.backwards hb (ha.valid hu) hn
    exact ((hm.back ha hu).resolve_left (fun h ↦ h.1 he)).2 hh

theorem fan_exact (L : Fan q i j w) (h : Walk p l q) (hp : p.Valid) (hf : Start p)
    (hw : Widths l x X) (hl : 2*X i < X w) (h₀ : ∀ m, 0 < height q z m)
    (hb : ∀ m, m ≠ j → X i ≤ X m) (ht : X j < X i) (hz : product ℝ l *ᵥ z ∈ cone p) :
    value p x (product ℝ l *ᵥ z) (pole l w) (-X i) = core i w X z := by
  have hh := one_narrow L.toLoop h hp hf hw hl h₀ hb ht hz
  rwa [due,ite_eq_right ((duo L).no_bill h hp),add_zero] at hh

end Strand

end Hinge

end Prism
end PMix.Fixed
