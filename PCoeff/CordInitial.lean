module

public import PCoeff.CordOffset

/-! # A prefix with the correct homology realizes the primitive displacement -/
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

variable {v : Fin k → ℝ}

namespace Thread
variable {e : Arrow (Fin k)} {C D : Fin k → List Bool} {y : Fin k → ℝ} {σ : Side}

open Rank
variable {α : Type} [Fintype α] {Y Z : α → ℝ} {F' : α → Fin k} {K : Fin k → List α} {m n : ℕ}

variable {P : Fin (n+1) → ℝ} {L : Fin (m+1) → ℝ} {I : Fin (n+1) → Fin k} {J : Fin (m+1) → Fin k}

variable {T : ℝ → ℝ}

variable {X : Fin k → ℝ} {M N : List (Arrow (Fin k))}

variable {f g : α → ℝ} {φ : ℝ → ℝ} {D' : Finset α} {u : ℝ}

variable {B' : Fin (m+1) → ℝ} {δ : ℝ}


theorem initial_match (hp : p.Valid) (hx : ∀ i, 0 < x i) (h : follows p x U t b)
    (hv : p.jump x ⬝ᵥ v = -d)
    (he : ∃ r : ℕ, 0 < r ∧ height p (vector (U.take r) - v) = 0)
    (hu : U ≠ []) : Match p x v t (t-d) := by
  obtain ⟨r,hr,hk⟩ := he
  have hn : U.take r ≠ [] := by
    apply List.length_pos_iff.mp
    rw [List.length_take]
    exact lt_min hr (List.length_pos_iff.mpr hu)
  have hl : follows p x (U.take r) t ((p.iet x)^[(U.take r).length] t) := by
    apply followed rfl
    intro j hj
    rw [List.getElem_take]
    exact leg h _ (hj.trans_le (List.length_take_le' _ _))
  have hz := endpoint hp hx hl
  rw [jump_eq hp hk,hv,← sub_eq_add_neg] at hz
  exact ⟨_,hn,hz ▸ hl,hk⟩

end Thread

end Hinge

end Prism
end PMix.Fixed
