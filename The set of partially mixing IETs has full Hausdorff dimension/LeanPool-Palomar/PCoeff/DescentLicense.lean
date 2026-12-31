module

public import PCoeff.DescentImpossible
public import PCoeff.FilGrowth
public import PCoeff.Predecessor

/-! # Histories satisfying every one-step cost inequality -/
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

namespace Descent
variable {S : Finset (Fin k)} {R : Rows (Fin k) → (Fin k → ℝ) → Prop}

inductive Licensed (d u : ℝ) :
    Rows (Fin k) → (Fin k → ℝ) → (Fin k → ℝ) → Prop
  | beginAt {p : Rows (Fin k)} {x z : Fin k → ℝ} (hp : p.Valid) (hz : z ∈ cone p) (hw : ∀ i, d ≤ x i) :
      Licensed d u p x z
  | add {p q : Rows (Fin k)} {x z : Fin k → ℝ} {e : Arrow (Fin k)}
      (earlier : Licensed d u p (e.matrix ℝ *ᵥ x) (e.matrix ℝ *ᵥ z)) (he : Step p e q)
      (fee : x e.winner ≤ d →
        |z e.winner| * min (x e.loser) (d - x e.winner) ≤ u) :
      Licensed d u q x z

theorem Licensed.data (h : Licensed d u q x z) : q.Valid ∧ z ∈ cone q := by
  induction h with
  | beginAt hp hz => exact ⟨hp,hz⟩
  | add _ he _ ih => exact ⟨he.valid ih.1,cone_step (signed he ih.1 _) ih.2⟩

def Before (p q : Rows (Fin k)) (e : Arrow (Fin k)) (x z : Fin k → ℝ) (d u : ℝ) :=
  Step p e q ∧ Licensed d u p (e.matrix ℝ *ᵥ x) (e.matrix ℝ *ᵥ z) ∧
  (x e.winner ≤ d → |z e.winner| * min (x e.loser) (d-x e.winner) ≤ u)

theorem Licensed.before (h : Licensed d u q x z) (hi : x i < d) :
    ∃ p e, Before p q e x z d u := by
  cases h with
  | beginAt _ _ hb => exact (hi.not_ge (hb _)).elim
  | add ha he hf => exact ⟨_,_,he,ha,hf⟩

end Descent

end Strand

end Hinge

end Prism
end PMix.Fixed
