module

public import PCoeff.CordArea

/-! # Reflecting a path across the transversal -/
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

namespace Mirror
open Shape Thread
variable {e : Arrow (Fin k)} {X y v : Fin k → ℝ} {C : List (Fin k)}


theorem word (hp : p.Valid) (hx : ∀ j, 0 < x j) (h : follows p x U a b) :
    follows (turn p) x U.reverse b a := by
  induction U generalizing a with
  | nil => exact Eq.symm h
  | cons i U ih =>
    rw [follows] at h
    rw [List.reverse_cons]
    apply follow_add (ih h.2)
    have ht : p.iet x a ∈ piece (turn p).top x i := arrives hp hx h.1
    refine ⟨ht,?_⟩
    change (turn p).iet x (p.iet x a) = a
    rw [(valid_turn hp).iet_apply hx ht,hp.iet_apply hx h.1]
    unfold turn
    simp only
    ring

theorem vector_flip (U : List (Fin k)) : vector U.reverse = vector U := by
  induction U with
  | nil => rfl
  | cons i U ih => rw [List.reverse_cons,append_vector,cons_vector i U,ih,add_comm]

theorem back (hp : p.Valid) (hx : ∀ j, 0 < x j) (h : Match p x v a b) :
    Match (turn p) x v b a := by
  obtain ⟨U,hu,hf,hk⟩ := h
  refine ⟨_,by simpa using hu,word hp hx hf,?_⟩
  rw [height_turn,vector_flip,hk,neg_zero]

end Mirror

end Hinge

end Prism
end PMix.Fixed
