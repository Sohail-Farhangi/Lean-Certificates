module

public import PCoeff.HingeGood

/-! # The branch forced by an isolated one-letter remainder -/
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


theorem remainder (hp : p.Valid) (hs : Simple p) (ht : p.top = A ++ [w] ∨ p.bottom = A ++ [w])
    (hz : ∀ m, 0 < height p z m) (hf : follows p x U a b)
    (hu : height p (vector U) = height p (Pi.single w 1)) :
    a ∈ piece p.top x w := by
  have hc := Shape.ray hp hs ht hz (x:=vector U) (c:=1) (counts_nn _)
    (by rwa [one_smul])
  rw [one_smul] at hc
  cases U with
  | nil =>
    have := congrFun hc w
    simp [vector] at this
  | cons i L =>
    rw [cons_vector,vector_one] at hc
    have hi : i = w := by
      by_contra he
      have hn : 0 ≤ vector L i := counts_nn _ _
      have hi := congrFun hc i
      simp [he] at hi
      linarith
    subst i
    exact hf.1

theorem suffix (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (h : follows p x U a t) (g : follows p x V b t) (hlen : U.length ≤ V.length) :
    ∃ W, V = W++U ∧ follows p x W b a := by
  induction U using List.reverseRecOn generalizing V t with
  | nil =>
    rw [follows] at h
    exact ⟨V,by simp,by rwa [h]⟩
  | append_singleton U i ih =>
    induction V using List.reverseRecOn with
    | nil => simp at hlen
    | append_singleton V j _ =>
      obtain ⟨c,hc,hi,hct⟩ := take_last h
      obtain ⟨d,hd,hj,hdt⟩ := take_last g
      obtain ⟨rfl,rfl⟩ := unique_pre hp hx hi hj (hct.trans hdt.symm)
      obtain ⟨W,rfl,hW⟩ := ih hc hd (by simpa using hlen)
      exact ⟨W,by simp,hW⟩

end Hinge

end Prism
end PMix.Fixed
