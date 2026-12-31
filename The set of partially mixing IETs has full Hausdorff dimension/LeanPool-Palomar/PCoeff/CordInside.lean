module

public import PCoeff.CordInitial

/-! # The extremal-ray argument for returns inside the induced interval -/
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


theorem inside (hp : p.Valid) (hs : Simple p) (ht : p.top = A ++ [w] ∨ p.bottom = A ++ [w])
    (hz : ∀ i, 0 < height p z i) (hx : ∀ i, 0 < x i)
    (hj : p.jump x w = -d) (h : Match p x (c • Pi.single w 1) t b) :
    Match p x (Pi.single w 1) t (t-d) := by
  obtain ⟨U,hu,hv,hw⟩ := h
  obtain ⟨i,L,rfl⟩ := List.exists_cons_of_ne_nil hu
  change row p (_ - _) = 0 at hw
  rw [map_sub,map_smul,sub_eq_zero] at hw
  have hc := Shape.ray hp hs ht hz
    (x:=vector (i::L)) (c:=c) (fun j ↦ counts_nn _ _) hw
  rw [cons_vector,vector_one] at hc
  have hi : i = w := by
    by_contra h
    have hn : 0 ≤ vector L i := counts_nn _ _
    have hi := congrFun hc i
    simp [h] at hi
    linarith
  subst i
  have hh : p.iet x t = t-d := by
    have he : p.iet x t = t + p.jump x w := hp.iet_apply hx hv.1
    rw [he,hj,sub_eq_add_neg]
  refine ⟨[w],by simp,⟨hv.1,hh⟩,?_⟩
  rw [vector_one,sub_self]
  exact map_zero (row p)

end Thread

end Hinge

end Prism
end PMix.Fixed
