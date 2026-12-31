module

public import PCoeff.FilSplit

/-! # The last win of the narrow label selects the exact correction -/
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


def faced (e : Arrow (Fin k)) (i w : Fin k) : Prop :=
  (e.side = Side.top ∧ e.loser = i) ∨ (e.side = Side.bottom ∧ e.loser = w)

def billed (l : List (Arrow (Fin k))) (i j w : Fin k) : Prop :=
  ∃ M e N, l = M ++ e::N ∧ e.winner = j ∧
    (∀ f ∈ N, f.winner ≠ j) ∧ faced e i w

theorem billed_tail (h : e.winner ≠ j ∨ ∃ f ∈ l, f.winner = j) :
    billed (e::l) i j w ↔ billed l i j w := by
  constructor
  · rintro ⟨M,a,N,he,ha,hu,hf⟩
    cases M with
    | nil =>
      simp only [List.nil_append,List.cons.injEq] at he
      rcases he with ⟨rfl,rfl⟩
      obtain ⟨f,h₁,h₂⟩ := h.resolve_left (not_not.mpr ha)
      exact (hu f h₁ h₂).elim
    | cons b M =>
      exact ⟨M,a,N,(List.cons.inj he).2,ha,hu,hf⟩
  rintro ⟨M,a,N,he,ha,hu,hf⟩
  exact ⟨e::M,a,N,by rw [he]; rfl,ha,hu,hf⟩

theorem billed_head (he : e.winner = j) (h : ∀ f ∈ l, f.winner ≠ j) :
    billed (e::l) i j w ↔ faced e i w := by
  constructor
  · rintro ⟨M,a,N,hh,ha,_,hf⟩
    cases M with
    | nil =>
      simp only [List.nil_append,List.cons.injEq] at hh
      rwa [hh.1]
    | cons b M =>
      exact (h a (by rw [(List.cons.inj hh).2]; simp) ha).elim
  exact fun hf ↦ ⟨[],e,l,rfl,he,h,hf⟩

end Strand

end Hinge

end Prism
end PMix.Fixed
