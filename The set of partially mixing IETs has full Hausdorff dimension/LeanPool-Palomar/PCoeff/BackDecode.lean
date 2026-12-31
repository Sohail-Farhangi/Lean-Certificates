module

public import PCoeff.Prior

/-! # Suffix decoding for any number of reverse returns -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Return
open PMix.Rauzy Pressure Matrix Finset Real
open scoped Matrix
variable {k N n m : ℕ} {r p : Rows (Fin k)} {A J l v : List (Arrow (Fin k))}

variable (C : Cut r A J)

open Radial Radial.Upper PMix.SectionMap
variable {x y z : Space k}

open PMix.Tree PMix.Tree.Branches
variable {a δ c : ℝ}

open Suspend PMix.Marker
variable (hs : r.Valid) (hc : Clean (A++J))


def back (w : List (Gaps r A J)) := past r (A ++ Rauzy.expand w)

theorem back_drop {w : List (Gaps r A J)} {i : Gaps r A J} (h : x ∈ back (w++[i])) :
    returnMatrix i *ᵥ x ∈ back w := by
  have he : A ++ Rauzy.expand (w++[i]) =
      A ++ Rauzy.expand w ++ Rauzy.segment A J i.val := by
    simp [Rauzy.expand]
  change product ℝ (A ++ Rauzy.expand (w++[i])) *ᵥ x ∈ interior (cone r) at h
  rw [he,product_append,← mulVec_mulVec] at h
  exact h

include C hs in
theorem back_prior {w : List (Gaps r A J)} {i : Gaps r A J} (h : x ∈ back (w++[i])) :
    x ∈ prior i := by
  obtain ⟨t,ht,he⟩ := prior_skip C w
  apply past_last ht hs
  have hh : t ++ (A ++ Rauzy.segment A J i.val) = A ++ Rauzy.expand (w++[i]) := by
    rw [← List.append_assoc,← he]
    simp [Rauzy.expand]
  rw [hh]
  exact h

include C hs hc

theorem back_unique {u w : List (Gaps r A J)} (hu : x ∈ back u) (hw : x ∈ back w)
    (h : u.length = w.length) : u = w := by
  induction u using List.reverseRecOn generalizing w x with
  | nil => exact (List.length_eq_zero_iff.mp h.symm).symm
  | append_singleton u i ih =>
    induction w using List.reverseRecOn with
    | nil => simp at h
    | append_singleton w j _ =>
      have he := prior_unique C hs hc (back_prior C hs hu) (back_prior C hs hw)
      subst j
      rw [ih (back_drop hu) (back_drop hw) (by simpa using h)]

theorem back_separate (n : ℕ) :
    Pairwise (Function.onFun Disjoint (fun w : Block r A J n ↦ back (List.ofFn w))) := by
  intro u w h
  exact Set.disjoint_left.mpr fun _ hu hw ↦ h (List.ofFn_injective
    (back_unique C hs hc hu hw (by simp)))

end Return

end PMix.Fixed
